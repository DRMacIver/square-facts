#!/usr/bin/env python3
"""Generate book figures from the persistent atlas and saved witnesses."""

from __future__ import annotations

import argparse
import csv
import json
import math
import struct
import zlib
from dataclasses import dataclass
from pathlib import Path

import numpy as np


@dataclass(frozen=True)
class CertificateInfo:
    path: Path
    valid: bool
    min_margin_lower: float | None


@dataclass(frozen=True)
class WitnessInfo:
    path: Path
    a: float
    b: float
    n: int
    certificates: tuple[CertificateInfo, ...]
    squares: tuple[dict[str, float], ...]


def tex_escape(text: object) -> str:
    replacements = {
        "\\": r"\textbackslash{}",
        "&": r"\&",
        "%": r"\%",
        "$": r"\$",
        "#": r"\#",
        "_": r"\_",
        "{": r"\{",
        "}": r"\}",
        "~": r"\textasciitilde{}",
        "^": r"\textasciicircum{}",
    }
    return "".join(replacements.get(char, char) for char in str(text))


def fmt_float(value: float) -> str:
    return f"{value:.6g}"


def write_png_rgb(path: Path, pixels: np.ndarray) -> None:
    pixels = np.asarray(pixels, dtype=np.uint8)
    if pixels.ndim != 3 or pixels.shape[2] != 3:
        raise ValueError("expected an RGB image array")
    height, width, _ = pixels.shape

    def chunk(tag: bytes, data: bytes) -> bytes:
        return (
            struct.pack(">I", len(data))
            + tag
            + data
            + struct.pack(">I", zlib.crc32(tag + data) & 0xFFFFFFFF)
        )

    raw = b"".join(b"\x00" + pixels[row].tobytes() for row in range(height))
    png = (
        b"\x89PNG\r\n\x1a\n"
        + chunk(b"IHDR", struct.pack(">IIBBBBB", width, height, 8, 2, 0, 0, 0))
        + chunk(b"IDAT", zlib.compress(raw, level=9))
        + chunk(b"IEND", b"")
    )
    path.write_bytes(png)


def interpolate_color(
    stops: list[tuple[float, tuple[int, int, int]]], value: float
) -> np.ndarray:
    value = min(1.0, max(0.0, value))
    for index in range(1, len(stops)):
        left_pos, left_color = stops[index - 1]
        right_pos, right_color = stops[index]
        if value <= right_pos:
            if right_pos == left_pos:
                ratio = 0.0
            else:
                ratio = (value - left_pos) / (right_pos - left_pos)
            left = np.array(left_color, dtype=np.float64)
            right = np.array(right_color, dtype=np.float64)
            return np.rint(left + ratio * (right - left)).astype(np.uint8)
    return np.array(stops[-1][1], dtype=np.uint8)


def heatmap_pixels(
    values: np.ndarray,
    minimum: int,
    maximum: int,
    stops: list[tuple[float, tuple[int, int, int]]],
    upscale: int = 3,
) -> np.ndarray:
    if upscale < 1 or upscale % 2 == 0:
        raise ValueError("upscale must be a positive odd integer")
    if maximum <= minimum:
        normalized = np.zeros_like(values, dtype=np.float64)
    else:
        normalized = (values.astype(np.float64) - minimum) / (maximum - minimum)

    palette = np.array(
        [interpolate_color(stops, index / 255.0) for index in range(256)],
        dtype=np.uint8,
    )
    indices = np.clip(np.rint(255.0 * normalized), 0, 255).astype(np.uint8)
    pixels = palette[indices]
    pixels = pixels.repeat(upscale, axis=0).repeat(upscale, axis=1)
    offset = upscale // 2
    if offset:
        # Center repeated endpoint samples on their grid coordinates.
        pixels = pixels[offset:-offset, offset:-offset, :]

    grid_step = 100 * upscale
    grid_color = np.array([55, 55, 55], dtype=np.uint8)
    pixels[::grid_step, :, :] = grid_color
    pixels[:, ::grid_step, :] = grid_color
    pixels[-1, :, :] = grid_color
    pixels[:, -1, :] = grid_color
    return pixels


def categorical_grid_pixels(
    cells: np.ndarray,
    palette: dict[int, tuple[int, int, int]],
    upscale: int = 3,
) -> np.ndarray:
    if upscale < 1 or upscale % 2 == 0:
        raise ValueError("upscale must be a positive odd integer")
    pixels = np.zeros((*cells.shape, 3), dtype=np.uint8)
    for value, color in palette.items():
        pixels[cells == value] = color
    pixels = pixels.repeat(upscale, axis=0).repeat(upscale, axis=1)
    offset = upscale // 2
    if offset:
        pixels = pixels[offset:-offset, offset:-offset, :]

    grid_step = 100 * upscale
    grid_color = np.array([55, 55, 55], dtype=np.uint8)
    pixels[::grid_step, :, :] = grid_color
    pixels[:, ::grid_step, :] = grid_color
    pixels[-1, :, :] = grid_color
    pixels[:, -1, :] = grid_color
    return pixels


def exact_level_region_pixels(
    lower: np.ndarray,
    upper: np.ndarray,
    value: int,
    upscale: int = 3,
) -> np.ndarray:
    classes = np.zeros(lower.shape, dtype=np.int8)
    exact = (lower == value) & (upper == value)
    possible = (lower < upper) & (lower <= value) & (value <= upper)
    classes[lower == upper] = 1
    classes[possible] = 2
    classes[exact] = 3
    oriented = image_orientation(classes)
    return categorical_grid_pixels(
        oriented,
        {
            0: (250, 250, 250),
            1: (250, 250, 250),
            2: (255, 220, 146),
            3: (34, 110, 142),
        },
        upscale=upscale,
    )


def read_atlas(path: Path) -> tuple[np.ndarray, np.ndarray]:
    entries: list[tuple[int, int, int, int]] = []
    max_i = 0
    max_j = 0
    with path.open(newline="") as file:
        for row in csv.DictReader(file):
            i = int(row["a_index"])
            j = int(row["b_index"])
            lower = int(row["lower"])
            upper = int(row["upper"])
            entries.append((i, j, lower, upper))
            max_i = max(max_i, i)
            max_j = max(max_j, j)

    lower = np.zeros((max_i + 1, max_j + 1), dtype=np.int16)
    upper = np.zeros((max_i + 1, max_j + 1), dtype=np.int16)
    seen = np.zeros((max_i + 1, max_j + 1), dtype=bool)
    for i, j, lo, hi in entries:
        lower[i, j] = lo
        upper[i, j] = hi
        seen[i, j] = True
    if not seen.all():
        raise SystemExit(f"atlas is missing {int((~seen).sum())} grid entries")
    return lower, upper


def image_orientation(values: np.ndarray) -> np.ndarray:
    return np.flipud(values.T)


def write_atlas_heatmap_set(
    atlas_path: Path,
    out_dir: Path,
    prefix: str,
    caption_name: str,
    label: str,
) -> str:
    lower, upper = read_atlas(atlas_path)
    gap = upper - lower
    points = int(lower.size)
    resolved = int((gap == 0).sum())
    max_gap = int(gap.max())
    max_lower = int(lower.max())
    max_upper = int(upper.max())

    lower_stops = [
        (0.0, (247, 252, 245)),
        (0.4, (161, 217, 155)),
        (0.7, (49, 163, 84)),
        (1.0, (0, 68, 27)),
    ]
    upper_stops = [
        (0.0, (247, 251, 255)),
        (0.4, (158, 202, 225)),
        (0.7, (49, 130, 189)),
        (1.0, (8, 48, 107)),
    ]
    gap_stops = [
        (0.0, (245, 245, 245)),
        (0.15, (255, 237, 160)),
        (0.45, (254, 178, 76)),
        (0.75, (240, 59, 32)),
        (1.0, (128, 0, 38)),
    ]

    write_png_rgb(
        out_dir / f"{prefix}_lower.png",
        heatmap_pixels(
            image_orientation(lower),
            int(lower.min()),
            max_lower,
            lower_stops,
        ),
    )
    write_png_rgb(
        out_dir / f"{prefix}_upper.png",
        heatmap_pixels(
            image_orientation(upper),
            int(upper.min()),
            max_upper,
            upper_stops,
        ),
    )
    write_png_rgb(
        out_dir / f"{prefix}_gap.png",
        heatmap_pixels(image_orientation(gap), 0, max_gap, gap_stops),
    )

    return "\n".join(
        [
            r"\begin{figure}[p]",
            r"\centering",
            r"\begin{minipage}{0.31\textwidth}",
            r"\centering",
            rf"\includegraphics[width=\linewidth]{{build/figures/{prefix}_lower.png}}",
            r"\par\small Lower bound",
            r"\end{minipage}\hfill",
            r"\begin{minipage}{0.31\textwidth}",
            r"\centering",
            rf"\includegraphics[width=\linewidth]{{build/figures/{prefix}_upper.png}}",
            r"\par\small Upper bound",
            r"\end{minipage}\hfill",
            r"\begin{minipage}{0.31\textwidth}",
            r"\centering",
            rf"\includegraphics[width=\linewidth]{{build/figures/{prefix}_gap.png}}",
            r"\par\small Gap",
            r"\end{minipage}",
            r"\caption{Generated "
            + caption_name
            + r" heatmaps from \texttt{"
            + tex_escape(atlas_path)
            + r"}.  The horizontal axis is \(a\), the vertical axis is \(b\),"
            + r" and both run from \(0\) to \(5\).  The current atlas has "
            + f"{points:,}"
            + r" grid points, "
            + f"{resolved:,}"
            + r" resolved points, and maximum gap "
            + f"{max_gap}"
            + r".  The largest displayed lower and upper bounds are "
            + f"{max_lower}"
            + r" and "
            + f"{max_upper}"
            + r", respectively.}",
            rf"\label{{{label}}}",
            r"\end{figure}",
            "",
        ]
    )


def generate_atlas_figures(atlas_path: Path, s_atlas_path: Path, out_dir: Path) -> None:
    tex = out_dir / "atlas_figures.tex"
    tex.write_text(
        write_atlas_heatmap_set(
            atlas_path,
            out_dir,
            "atlas",
            r"\(\Nmax\) atlas",
            "fig:atlas-heatmaps",
        )
        + "\n"
        + write_atlas_heatmap_set(
            s_atlas_path,
            out_dir,
            "s_atlas",
            r"\(\Smax\) atlas",
            "fig:s-atlas-heatmaps",
        )
    )


def exact_region_figure_tex(
    atlas_path: Path,
    value: int,
    points: int,
    exact_count: int,
    possible_count: int,
) -> str:
    legend = [
        r"\begin{tikzpicture}[baseline=-0.5ex]",
        r"\fill[draw=black!40,fill=blue!70!black] (0,0) rectangle (0.18,0.18);",
        r"\end{tikzpicture}"
        + rf" exact \(\Nmax={value}\)",
    ]
    if possible_count:
        legend.extend(
            [
                r"\quad",
                r"\begin{tikzpicture}[baseline=-0.5ex]",
                r"\fill[draw=black!40,fill=orange!35] (0,0) rectangle (0.18,0.18);",
                r"\end{tikzpicture}"
                + rf" unresolved cells with \(L\leq {value}\leq U\)",
            ]
        )
        unresolved_sentence = (
            f"{possible_count:,}"
            + r" unresolved grid points still have this value inside their stored"
            + r" interval out of "
            + f"{points:,}"
            + r" total grid points."
        )
    else:
        legend.append(
            rf"\quad No unresolved grid cell currently has \(L\leq {value}\leq U\)."
        )
        unresolved_sentence = (
            r"no unresolved grid point still has this value inside its stored"
            + r" interval."
        )

    return "\n".join(
        [
            r"\begin{figure}[htbp]",
            r"\centering",
            rf"\includegraphics[width=0.58\textwidth]{{build/figures/exact_nmax_{value}_region.png}}",
            r"\par\small",
            *legend,
            r"\caption{Generated \(0.01\)-grid atlas map for "
            + rf"\(\Nmax={value}\), read from \texttt{{"
            + tex_escape(atlas_path)
            + r"}.  The horizontal axis is \(a\), the vertical axis is \(b\),"
            + r" and both run from \(0\) to \(5\).  The atlas currently has "
            + f"{exact_count:,}"
            + rf" grid points certified with exact value \({value}\), and "
            + unresolved_sentence
            + r" Unshaded cells are resolved to another value or have intervals"
            + r" that do not contain this value.}",
            rf"\label{{fig:exact-nmax-{value}-region}}",
            r"\end{figure}",
            "",
        ]
    )


def generate_exact_region_figures(atlas_path: Path, out_dir: Path) -> None:
    lower, upper = read_atlas(atlas_path)
    points = int(lower.size)
    for value in (2, 3, 4):
        exact = (lower == value) & (upper == value)
        possible = (lower < upper) & (lower <= value) & (value <= upper)
        write_png_rgb(
            out_dir / f"exact_nmax_{value}_region.png",
            exact_level_region_pixels(lower, upper, value),
        )
        (out_dir / f"exact_nmax_{value}_region.tex").write_text(
            exact_region_figure_tex(
                atlas_path,
                value,
                points,
                int(exact.sum()),
                int(possible.sum()),
            )
        )


def certificate_map(cert_dir: Path) -> dict[Path, list[CertificateInfo]]:
    by_witness: dict[Path, list[CertificateInfo]] = {}
    for path in sorted(cert_dir.glob("*.json")):
        with path.open() as file:
            raw = json.load(file)
        witness = Path(str(raw.get("witness", "")))
        if not witness.is_absolute():
            witness = Path.cwd() / witness
        info = CertificateInfo(
            path=path,
            valid=bool(raw.get("valid", False)),
            min_margin_lower=(
                float(raw["min_margin_lower"])
                if raw.get("min_margin_lower") is not None
                else None
            ),
        )
        by_witness.setdefault(witness.resolve(), []).append(info)
    return by_witness


def read_witnesses(witness_dir: Path) -> list[WitnessInfo]:
    certs = certificate_map(witness_dir / "certificates")
    witnesses: list[WitnessInfo] = []
    for path in sorted((witness_dir / "candidates").glob("*.json")):
        with path.open() as file:
            raw = json.load(file)
        squares = tuple(
            {
                "x": float(square["x"]),
                "y": float(square["y"]),
                "theta": float(square["theta"]),
            }
            for square in raw.get("squares", [])
        )
        witnesses.append(
            WitnessInfo(
                path=path,
                a=float(raw["a"]),
                b=float(raw["b"]),
                n=int(raw.get("n", len(squares))),
                certificates=tuple(certs.get(path.resolve(), [])),
                squares=squares,
            )
        )
    witnesses.sort(
        key=lambda witness: (witness.a, witness.b, witness.n, witness.path.name)
    )
    return witnesses


def square_corners(square: dict[str, float]) -> list[tuple[float, float]]:
    x = square["x"]
    y = square["y"]
    theta = square["theta"]
    c = math.cos(theta)
    s = math.sin(theta)
    u = (0.5 * c, 0.5 * s)
    v = (-0.5 * s, 0.5 * c)
    return [
        (x - u[0] - v[0], y - u[1] - v[1]),
        (x + u[0] - v[0], y + u[1] - v[1]),
        (x + u[0] + v[0], y + u[1] + v[1]),
        (x - u[0] + v[0], y - u[1] + v[1]),
    ]


def tikz_point(point: tuple[float, float]) -> str:
    return f"({point[0]:.6f},{point[1]:.6f})"


def valid_certificates(witness: WitnessInfo) -> tuple[CertificateInfo, ...]:
    return tuple(certificate for certificate in witness.certificates if certificate.valid)


def is_tightened_witness(witness: WitnessInfo) -> bool:
    stem = witness.path.stem
    return "-tight" in stem and "-raw" not in stem


def gallery_witnesses(witnesses: list[WitnessInfo]) -> list[WitnessInfo]:
    return [
        witness
        for witness in witnesses
        if is_tightened_witness(witness) and valid_certificates(witness)
    ]


def witness_tikzpicture(witness: WitnessInfo) -> str:
    x_grid = math.ceil(witness.a)
    y_grid = math.ceil(witness.b)
    lines = [
        r"\begin{tikzpicture}[x=1cm,y=1cm,line join=round,line cap=round]",
        rf"\fill[black!3] (0,0) rectangle ({witness.a:.6f},{witness.b:.6f});",
        r"\begin{scope}",
        rf"\clip (0,0) rectangle ({witness.a:.6f},{witness.b:.6f});",
        rf"\draw[step=1,black!10,very thin] (0,0) grid ({x_grid},{y_grid});",
        r"\end{scope}",
        rf"\draw[black!65,line width=0.6pt] (0,0) rectangle ({witness.a:.6f},{witness.b:.6f});",
    ]
    for square in witness.squares:
        corners = " -- ".join(tikz_point(point) for point in square_corners(square))
        lines.append(
            r"\path[fill=cyan!12,draw=blue!70!black,line width=0.22pt] "
            + corners
            + r" -- cycle;"
        )
    for square in witness.squares:
        lines.append(
            rf"\fill[black] ({square['x']:.6f},{square['y']:.6f}) circle (0.025);"
        )
    lines.extend(
        [
            r"\end{tikzpicture}%",
        ]
    )
    return "\n".join(lines)


def witness_panel(witness: WitnessInfo) -> str:
    cert = valid_certificates(witness)[0]
    label = (
        rf"\(\Nmax({fmt_float(witness.a)},{fmt_float(witness.b)})\geq {witness.n}\)"
    )
    if cert.min_margin_lower is not None:
        label += rf"\par margin \(\geq {cert.min_margin_lower:.3g}\)"
    return "\n".join(
        [
            r"\begin{minipage}[t]{0.31\textwidth}",
            r"\centering",
            r"\makebox[\linewidth][c]{%",
            r"\resizebox{!}{0.115\textheight}{%",
            witness_tikzpicture(witness),
            r"}%",
            r"}",
            r"\par\scriptsize " + label,
            r"\end{minipage}",
        ]
    )


def witness_gallery_page(
    witnesses: list[WitnessInfo], page_index: int, page_count: int
) -> str:
    columns = 3
    lines = [
        r"\begin{figure}[p]",
        r"\centering",
    ]
    for index, witness in enumerate(witnesses):
        if index > 0 and index % columns == 0:
            lines.append(r"\par\vspace{0.8em}")
        elif index % columns != 0:
            lines.append(r"\hfill")
        lines.append(witness_panel(witness))
    lines.extend(
        [
            r"\caption{Certified tightened witness placements, group "
            + f"{page_index}"
            + r" of "
            + f"{page_count}"
            + r".  Each panel shows the center rectangle and one certified"
            + r" unit-square placement; the panel label gives the resulting"
            + r" lower bound and certified minimum separating-axis margin.}",
            rf"\label{{fig:witness-gallery-{page_index}}}",
            r"\end{figure}",
            "",
        ]
    )
    return "\n".join(lines)


def generate_witness_gallery(witness_dir: Path, out_dir: Path) -> None:
    witnesses = gallery_witnesses(read_witnesses(witness_dir))
    tex = out_dir / "witness_gallery.tex"
    if not witnesses:
        tex.write_text(
            r"\begin{remark}No certified tightened witness candidates were found under "
            + r"\texttt{"
            + tex_escape(witness_dir / "candidates")
            + r"}.\end{remark}"
            + "\n"
        )
        return
    witnesses_per_page = 9
    pages = [
        witnesses[index : index + witnesses_per_page]
        for index in range(0, len(witnesses), witnesses_per_page)
    ]
    tex.write_text(
        "\n".join(
            witness_gallery_page(page, index + 1, len(pages))
            for index, page in enumerate(pages)
        )
    )


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser()
    parser.add_argument("--atlas-path", type=Path, default=Path("atlas/bounds.csv"))
    parser.add_argument("--s-atlas-path", type=Path, default=Path("atlas/s_bounds.csv"))
    parser.add_argument("--witness-dir", type=Path, default=Path("witnesses"))
    parser.add_argument("--out-dir", type=Path, default=Path("build/figures"))
    return parser.parse_args()


def main() -> None:
    args = parse_args()
    args.out_dir.mkdir(parents=True, exist_ok=True)
    generate_atlas_figures(args.atlas_path, args.s_atlas_path, args.out_dir)
    generate_exact_region_figures(args.atlas_path, args.out_dir)
    generate_witness_gallery(args.witness_dir, args.out_dir)
    print(f"Wrote generated book figures under {args.out_dir}")


if __name__ == "__main__":
    main()
