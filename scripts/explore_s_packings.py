#!/usr/bin/env python3
"""Mine quick contained-packing consequences for the persistent atlases.

This is an opt-in exploration helper.  It never runs atlas closure and it does
not belong on the routine ``make atlas`` path.  The script reads existing
contained witnesses, optionally parses simple Kingbird SVG witnesses, mines
axis-aligned bounding rectangles of subsets, writes only candidates that improve
the current atlases, and can certify those candidates with the existing Rust
interval checker.
"""

from __future__ import annotations

import argparse
import csv
import hashlib
import json
import math
import re
import subprocess
import xml.etree.ElementTree as ET
from dataclasses import dataclass
from decimal import Decimal, ROUND_CEILING
from pathlib import Path


IDENTITY = ((1.0, 0.0, 0.0), (0.0, 1.0, 0.0), (0.0, 0.0, 1.0))
XLINK_HREF = "{http://www.w3.org/1999/xlink}href"


@dataclass(frozen=True)
class Square:
    x: float
    y: float
    theta: float


@dataclass(frozen=True)
class SourcePacking:
    label: str
    source: str
    squares: tuple[Square, ...]


@dataclass(frozen=True)
class Discovery:
    kind: str
    key: tuple[int, int]
    count: int
    previous: int
    source: SourcePacking
    indices: tuple[int, ...]

    def gain(self) -> int:
        return self.count - self.previous


def parser() -> argparse.ArgumentParser:
    argument_parser = argparse.ArgumentParser(
        description="Mine quick S_max/N_max lower-bound witnesses from contained packings."
    )
    argument_parser.add_argument("--atlas-path", type=Path, default=Path("atlas/bounds.csv"))
    argument_parser.add_argument(
        "--s-atlas-path", type=Path, default=Path("atlas/s_bounds.csv")
    )
    argument_parser.add_argument(
        "--s-cert-dir", type=Path, default=Path("s_witnesses/certificates")
    )
    argument_parser.add_argument(
        "--s-candidate-dir", type=Path, default=Path("s_witnesses/candidates")
    )
    argument_parser.add_argument(
        "--n-candidate-dir", type=Path, default=Path("witnesses/candidates")
    )
    argument_parser.add_argument(
        "--n-cert-dir", type=Path, default=Path("witnesses/certificates")
    )
    argument_parser.add_argument("--scale", type=int, default=100)
    argument_parser.add_argument("--max-index", type=int, default=500)
    argument_parser.add_argument(
        "--kingbird-svg",
        type=Path,
        action="append",
        default=[],
        help="also parse this committed Kingbird SVG as a source packing",
    )
    argument_parser.add_argument(
        "--write",
        action="store_true",
        help="write improving candidate JSON files",
    )
    argument_parser.add_argument(
        "--certify",
        action="store_true",
        help="certify written candidates with target/release/certify-packing",
    )
    argument_parser.add_argument(
        "--certifier",
        type=Path,
        default=Path("target/release/certify-packing"),
    )
    argument_parser.add_argument(
        "--max-new",
        type=int,
        default=0,
        help="maximum discoveries to write/certify; 0 means no limit",
    )
    return argument_parser


def read_lower_atlas(path: Path) -> dict[tuple[int, int], int]:
    with path.open(newline="") as file:
        return {
            (int(row["a_index"]), int(row["b_index"])): int(row["lower"])
            for row in csv.DictReader(file)
        }


def ceil_scaled(value: float, scale: int) -> int:
    # The candidate is certified afterwards; this upward nudge avoids emitting
    # rectangles that fail only because of binary floating-point underestimates.
    decimal_value = Decimal(str(value)) + Decimal("1e-10")
    return int((decimal_value * scale).to_integral_value(rounding=ROUND_CEILING))


def grid_text(index: int, scale: int) -> str:
    whole, frac = divmod(index, scale)
    return f"{whole}.{frac:0{len(str(scale - 1))}d}"


def matmul(left: tuple[tuple[float, ...], ...], right: tuple[tuple[float, ...], ...]):
    return (
        (
            left[0][0] * right[0][0] + left[0][1] * right[1][0],
            left[0][0] * right[0][1] + left[0][1] * right[1][1],
            left[0][0] * right[0][2]
            + left[0][1] * right[1][2]
            + left[0][2],
        ),
        (
            left[1][0] * right[0][0] + left[1][1] * right[1][0],
            left[1][0] * right[0][1] + left[1][1] * right[1][1],
            left[1][0] * right[0][2]
            + left[1][1] * right[1][2]
            + left[1][2],
        ),
        (0.0, 0.0, 1.0),
    )


def translate(x: float, y: float):
    return ((1.0, 0.0, x), (0.0, 1.0, y), (0.0, 0.0, 1.0))


def scale_matrix(x: float, y: float):
    return ((x, 0.0, 0.0), (0.0, y, 0.0), (0.0, 0.0, 1.0))


def rotate(degrees: float):
    angle = math.radians(degrees)
    cosine = math.cos(angle)
    sine = math.sin(angle)
    return ((cosine, -sine, 0.0), (sine, cosine, 0.0), (0.0, 0.0, 1.0))


def number_tokens(text: str) -> list[float]:
    pattern = r"-?\d+(?:\.\d*)?(?:[eE][-+]?\d+)?|-?\.\d+(?:[eE][-+]?\d+)?"
    return [float(token) for token in re.findall(pattern, text.replace(",", " "))]


def parse_transform(text: str | None):
    matrix = IDENTITY
    if not text:
        return matrix

    for name, raw_args in re.findall(r"(translate|scale|rotate)\(([^)]*)\)", text):
        values = number_tokens(raw_args)
        if name == "translate":
            transform = translate(values[0], values[1] if len(values) > 1 else 0.0)
        elif name == "scale":
            transform = scale_matrix(values[0], values[1] if len(values) > 1 else values[0])
        elif len(values) == 1:
            transform = rotate(values[0])
        else:
            transform = matmul(
                matmul(translate(values[1], values[2]), rotate(values[0])),
                translate(-values[1], -values[2]),
            )
        matrix = matmul(matrix, transform)
    return matrix


def apply_matrix(matrix, x: float, y: float) -> tuple[float, float]:
    return (
        matrix[0][0] * x + matrix[0][1] * y + matrix[0][2],
        matrix[1][0] * x + matrix[1][1] * y + matrix[1][2],
    )


def matrix_theta(matrix) -> float:
    return math.atan2(matrix[1][0], matrix[0][0]) % (math.pi / 2)


def is_unit_isometry(matrix) -> bool:
    x_norm = math.hypot(matrix[0][0], matrix[1][0])
    y_norm = math.hypot(matrix[0][1], matrix[1][1])
    dot = matrix[0][0] * matrix[0][1] + matrix[1][0] * matrix[1][1]
    return abs(x_norm - 1.0) < 1e-8 and abs(y_norm - 1.0) < 1e-8 and abs(dot) < 1e-8


def parse_path_points(data: str) -> list[tuple[float, float]]:
    tokens = re.findall(
        r"[MLHVZmlhvz]|-?\d+(?:\.\d*)?(?:[eE][-+]?\d+)?|-?\.\d+(?:[eE][-+]?\d+)?",
        data.replace(",", " "),
    )
    points: list[tuple[float, float]] = []
    command: str | None = None
    x = y = 0.0
    index = 0
    while index < len(tokens):
        if re.fullmatch(r"[A-Za-z]", tokens[index]):
            command = tokens[index]
            index += 1
        if command in {"Z", "z"}:
            break
        if command in {"M", "L"}:
            x = float(tokens[index])
            y = float(tokens[index + 1])
            index += 2
            points.append((x, y))
            command = "L" if command == "M" else command
        elif command == "H":
            x = float(tokens[index])
            index += 1
            points.append((x, y))
        elif command == "V":
            y = float(tokens[index])
            index += 1
            points.append((x, y))
        else:
            return []
    return points


def point_in_polygon(point: tuple[float, float], polygon: list[tuple[float, float]]) -> bool:
    x, y = point
    inside = False
    for index, (x1, y1) in enumerate(polygon):
        x2, y2 = polygon[(index + 1) % len(polygon)]
        if (y1 > y) != (y2 > y):
            crossing = (x2 - x1) * (y - y1) / (y2 - y1) + x1
            if x < crossing:
                inside = not inside
    return inside


def split_rect(element: ET.Element, matrix, out: list[Square]) -> None:
    style = element.attrib.get("style", "")
    if "fill:white" in style or element.attrib.get("id") == "outer":
        return
    width = float(element.attrib.get("width", "0"))
    height = float(element.attrib.get("height", "0"))
    x = float(element.attrib.get("x", "0"))
    y = float(element.attrib.get("y", "0"))
    width_int = round(width)
    height_int = round(height)
    if (
        width_int <= 0
        or height_int <= 0
        or abs(width - width_int) > 1e-8
        or abs(height - height_int) > 1e-8
        or not is_unit_isometry(matrix)
    ):
        return
    theta = matrix_theta(matrix)
    for i in range(width_int):
        for j in range(height_int):
            center_x, center_y = apply_matrix(matrix, x + i + 0.5, y + j + 0.5)
            out.append(Square(center_x, center_y, theta))


def split_path(element: ET.Element, matrix, out: list[Square]) -> None:
    if "fill:none" in element.attrib.get("style", "") or not is_unit_isometry(matrix):
        return
    points = parse_path_points(element.attrib.get("d", ""))
    if len(points) < 3:
        return
    theta = matrix_theta(matrix)
    min_x = math.floor(min(x for x, _ in points))
    max_x = math.ceil(max(x for x, _ in points))
    min_y = math.floor(min(y for _, y in points))
    max_y = math.ceil(max(y for _, y in points))
    for i in range(min_x, max_x):
        for j in range(min_y, max_y):
            if point_in_polygon((i + 0.5, j + 0.5), points):
                center_x, center_y = apply_matrix(matrix, i + 0.5, j + 0.5)
                out.append(Square(center_x, center_y, theta))


def parse_kingbird_svg(path: Path) -> SourcePacking:
    text = path.read_text()
    entities = dict(re.findall(r'<!ENTITY\s+(\w+)\s+"([^"]+)"', text))
    for name, value in entities.items():
        text = text.replace(f"&{name};", value)
    text = re.sub(r"<!DOCTYPE[\s\S]*?\]>", "", text)
    root = ET.fromstring(text)
    id_map = {
        element.attrib["id"]: element
        for element in root.iter()
        if "id" in element.attrib
    }
    squares: list[Square] = []

    def traverse_ref(element: ET.Element, matrix) -> None:
        tag = element.tag.rsplit("}", 1)[-1]
        current = matmul(matrix, parse_transform(element.attrib.get("transform")))
        if tag == "rect":
            split_rect(element, current, squares)
        elif tag == "path":
            split_path(element, current, squares)
        elif tag == "use":
            href = element.attrib.get(XLINK_HREF) or element.attrib.get("href")
            if href and href.startswith("#") and href[1:] != "outer":
                traverse_ref(id_map[href[1:]], current)
            return
        if tag != "defs":
            for child in list(element):
                traverse_ref(child, current)

    def traverse(element: ET.Element, matrix) -> None:
        tag = element.tag.rsplit("}", 1)[-1]
        if tag == "defs":
            return
        current = matmul(matrix, parse_transform(element.attrib.get("transform")))
        if tag == "use":
            href = element.attrib.get(XLINK_HREF) or element.attrib.get("href")
            if href and href.startswith("#") and href[1:] != "outer":
                x = float(element.attrib.get("x", "0"))
                y = float(element.attrib.get("y", "0"))
                traverse_ref(id_map[href[1:]], matmul(current, translate(x, y)))
            return
        if tag == "rect":
            split_rect(element, current, squares)
        elif tag == "path":
            split_path(element, current, squares)
        for child in list(element):
            traverse(child, current)

    traverse(root, IDENTITY)
    deduped = {
        (round(square.x, 9), round(square.y, 9), round(square.theta, 9)): square
        for square in squares
    }
    side = entities.get("s", "unknown")
    return SourcePacking(
        label=path.stem,
        source=f"Kingbird SVG import {path.name}; side={side}",
        squares=tuple(deduped.values()),
    )


def read_certified_sources(cert_dir: Path) -> list[SourcePacking]:
    sources: list[SourcePacking] = []
    if not cert_dir.exists():
        return sources
    for path in sorted(cert_dir.glob("*.json")):
        with path.open() as file:
            certificate = json.load(file)
        if not certificate.get("valid") or not certificate.get("contained"):
            continue
        witness_path = Path(str(certificate["witness"]))
        with witness_path.open() as file:
            witness = json.load(file)
        squares = tuple(
            Square(float(square["x"]), float(square["y"]), float(square["theta"]))
            for square in witness["squares"]
        )
        sources.append(
            SourcePacking(
                label=path.stem.removesuffix(".cert"),
                source=f"{certificate.get('source', witness.get('source', ''))}; subset_source={path.name}",
                squares=squares,
            )
        )
    return sources


def square_box(square: Square) -> tuple[float, float, float, float]:
    radius = 0.5 * (abs(math.cos(square.theta)) + abs(math.sin(square.theta)))
    return (
        square.x - radius,
        square.x + radius,
        square.y - radius,
        square.y + radius,
    )


def add_best(
    best: dict[tuple[str, tuple[int, int]], Discovery],
    discovery: Discovery,
) -> None:
    key = (discovery.kind, discovery.key)
    previous = best.get(key)
    if previous is None or (
        discovery.count,
        discovery.gain(),
        -len(discovery.indices),
    ) > (previous.count, previous.gain(), -len(previous.indices)):
        best[key] = discovery


def mine_s_discoveries(
    source: SourcePacking,
    s_lower: dict[tuple[int, int], int],
    scale: int,
    max_index: int,
) -> list[Discovery]:
    boxes = [square_box(square) for square in source.squares]
    lefts = sorted({box[0] for box in boxes})
    rights = sorted({box[1] for box in boxes})
    bottoms = sorted({box[2] for box in boxes})
    tops = sorted({box[3] for box in boxes})
    best: dict[tuple[str, tuple[int, int]], Discovery] = {}

    for left in lefts:
        for right in rights:
            if right < left:
                continue
            width_index = ceil_scaled(right - left, scale)
            if width_index > max_index:
                continue
            x_indices = [
                index
                for index, box in enumerate(boxes)
                if box[0] >= left - 1e-10 and box[1] <= right + 1e-10
            ]
            for bottom in bottoms:
                for top in tops:
                    if top < bottom:
                        continue
                    height_index = ceil_scaled(top - bottom, scale)
                    if height_index > max_index:
                        continue
                    indices = tuple(
                        index
                        for index in x_indices
                        if boxes[index][2] >= bottom - 1e-10
                        and boxes[index][3] <= top + 1e-10
                    )
                    count = len(indices)
                    if count == 0:
                        continue
                    key = (width_index, height_index)
                    previous = s_lower.get(key, 0)
                    if count > previous:
                        add_best(
                            best,
                            Discovery("s", key, count, previous, source, indices),
                        )
    return list(best.values())


def mine_n_discoveries(
    source: SourcePacking,
    n_lower: dict[tuple[int, int], int],
    scale: int,
    max_index: int,
) -> list[Discovery]:
    xs = sorted({square.x for square in source.squares})
    ys = sorted({square.y for square in source.squares})
    best: dict[tuple[str, tuple[int, int]], Discovery] = {}

    for left in xs:
        for right in xs:
            if right < left:
                continue
            width_index = ceil_scaled(right - left, scale)
            if width_index > max_index:
                continue
            x_indices = [
                index
                for index, square in enumerate(source.squares)
                if left - 1e-10 <= square.x <= right + 1e-10
            ]
            for bottom in ys:
                for top in ys:
                    if top < bottom:
                        continue
                    height_index = ceil_scaled(top - bottom, scale)
                    if height_index > max_index:
                        continue
                    indices = tuple(
                        index
                        for index in x_indices
                        if bottom - 1e-10 <= source.squares[index].y <= top + 1e-10
                    )
                    count = len(indices)
                    if count == 0:
                        continue
                    key = (width_index, height_index)
                    previous = n_lower.get(key, 0)
                    if count > previous:
                        add_best(
                            best,
                            Discovery("n", key, count, previous, source, indices),
                        )
    return list(best.values())


def slug(text: str) -> str:
    cleaned = re.sub(r"[^A-Za-z0-9]+", "-", text).strip("-").lower()
    return cleaned[:80] or "source"


def discovery_stem(discovery: Discovery, scale: int) -> str:
    digest = hashlib.sha1(
        (
            discovery.kind
            + discovery.source.label
            + repr(discovery.key)
            + repr(discovery.indices)
        ).encode()
    ).hexdigest()[:10]
    a_index, b_index = discovery.key
    return (
        f"explore-{discovery.kind}-subset-{slug(discovery.source.label)}-"
        f"{grid_text(a_index, scale).replace('.', 'p')}x"
        f"{grid_text(b_index, scale).replace('.', 'p')}-"
        f"n{discovery.count}-{digest}"
    )


def subset_candidate(discovery: Discovery, scale: int) -> dict[str, object]:
    a_index, b_index = discovery.key
    width = a_index / scale
    height = b_index / scale
    subset = [discovery.source.squares[index] for index in discovery.indices]

    if discovery.kind == "s":
        boxes = [square_box(square) for square in subset]
        min_x = min(box[0] for box in boxes)
        max_x = max(box[1] for box in boxes)
        min_y = min(box[2] for box in boxes)
        max_y = max(box[3] for box in boxes)
    else:
        min_x = min(square.x for square in subset)
        max_x = max(square.x for square in subset)
        min_y = min(square.y for square in subset)
        max_y = max(square.y for square in subset)

    raw_width = max_x - min_x
    raw_height = max_y - min_y
    shift_x = -min_x + max(0.0, width - raw_width) / 2.0
    shift_y = -min_y + max(0.0, height - raw_height) / 2.0
    return {
        "a": width,
        "b": height,
        "n": discovery.count,
        "source": (
            f"explore_s_packings subset mine; kind={discovery.kind}; "
            f"source={discovery.source.source}"
        ),
        "squares": [
            {
                "x": square.x + shift_x,
                "y": square.y + shift_y,
                "theta": square.theta,
            }
            for square in subset
        ],
    }


def write_json(path: Path, payload: dict[str, object]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp_path = path.with_suffix(path.suffix + ".tmp")
    with tmp_path.open("w") as file:
        json.dump(payload, file, indent=2)
        file.write("\n")
    tmp_path.replace(path)


def certify_candidate(
    certifier: Path,
    candidate_path: Path,
    cert_path: Path,
    contained: bool,
) -> bool:
    command = [str(certifier), str(candidate_path), "--cert-out", str(cert_path)]
    if contained:
        command.append("--contained")
    result = subprocess.run(command, text=True, capture_output=True, check=False)
    if result.returncode == 0:
        print(result.stdout.strip())
        return True
    print(f"certification failed for {candidate_path}:")
    if result.stdout.strip():
        print(result.stdout.strip())
    if result.stderr.strip():
        print(result.stderr.strip())
    return False


def valid_certificate(path: Path) -> bool:
    if not path.exists():
        return False
    with path.open() as file:
        certificate = json.load(file)
    return bool(certificate.get("valid"))


def main() -> None:
    args = parser().parse_args()
    n_lower = read_lower_atlas(args.atlas_path)
    s_lower = read_lower_atlas(args.s_atlas_path)
    sources = read_certified_sources(args.s_cert_dir)
    sources.extend(parse_kingbird_svg(path) for path in args.kingbird_svg)

    best: dict[tuple[str, tuple[int, int]], Discovery] = {}
    for source in sources:
        for discovery in mine_s_discoveries(
            source, s_lower, args.scale, args.max_index
        ):
            add_best(best, discovery)
        for discovery in mine_n_discoveries(
            source, n_lower, args.scale, args.max_index
        ):
            add_best(best, discovery)

    discoveries = sorted(
        best.values(),
        key=lambda discovery: (
            discovery.kind,
            -discovery.gain(),
            -discovery.count,
            discovery.key,
            discovery.source.label,
        ),
    )
    if args.max_new:
        discoveries = discoveries[: args.max_new]

    print(
        f"mined {len(discoveries)} improving subset candidates "
        f"from {len(sources)} source packings"
    )
    for discovery in discoveries:
        a_index, b_index = discovery.key
        print(
            f"{discovery.kind.upper()} {grid_text(a_index, args.scale)} x "
            f"{grid_text(b_index, args.scale)}: "
            f"{discovery.previous} -> {discovery.count} "
            f"from {discovery.source.label}"
        )

    if not args.write:
        return

    if args.certify and not args.certifier.exists():
        raise SystemExit(f"certifier not found: {args.certifier}")

    wrote = certified = failed = 0
    for discovery in discoveries:
        stem = discovery_stem(discovery, args.scale)
        if discovery.kind == "s":
            candidate_path = args.s_candidate_dir / f"{stem}.json"
            cert_path = args.s_cert_dir / f"{stem}.cert.json"
        else:
            candidate_path = args.n_candidate_dir / f"{stem}.json"
            cert_path = args.n_cert_dir / f"{stem}.cert.json"

        write_json(candidate_path, subset_candidate(discovery, args.scale))
        wrote += 1
        if args.certify:
            ok = valid_certificate(cert_path) or certify_candidate(
                args.certifier,
                candidate_path,
                cert_path,
                contained=discovery.kind == "s",
            )
            if ok:
                certified += 1
            else:
                failed += 1
                candidate_path.unlink(missing_ok=True)

    print(f"wrote {wrote} candidates")
    if args.certify:
        print(f"certified {certified} candidates; failed {failed}")


if __name__ == "__main__":
    main()
