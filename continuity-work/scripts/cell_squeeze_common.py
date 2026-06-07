"""Shared records and constructors for cell squeeze diagnostics."""

from __future__ import annotations

import csv
import math
from dataclasses import dataclass
from pathlib import Path


@dataclass(frozen=True)
class AtlasCell:
    a_index: int
    b_index: int
    a: float
    b: float
    lower: int
    upper: int
    lower_source: str
    upper_source: str


@dataclass(frozen=True)
class AtlasData:
    path: Path
    scale: int
    cells: dict[tuple[int, int], AtlasCell]

    def cell(self, a_index: int, b_index: int) -> AtlasCell:
        try:
            return self.cells[(a_index, b_index)]
        except KeyError as exc:
            raise SystemExit(
                f"atlas cell ({a_index},{b_index}) not found in {self.path}"
            ) from exc


@dataclass(frozen=True)
class CertificateInfo:
    path: Path
    valid: bool
    witness_path: Path
    a_index: int
    b_index: int
    n: int


@dataclass(frozen=True)
class WitnessRecord:
    label: str
    path: Path
    n: int
    declared_a: float
    declared_b: float
    span_width: float
    span_height: float
    width_index: int
    height_index: int
    source: str
    valid: bool
    square_indices: tuple[int, ...]
    raw_squares: tuple[dict[str, object], ...]
    lp_supported: bool = True
    certificate: CertificateInfo | None = None

    def fits_direct(self, a_index: int, b_index: int) -> bool:
        return self.width_index <= a_index and self.height_index <= b_index

    def fits_swapped(self, a_index: int, b_index: int) -> bool:
        return self.height_index <= a_index and self.width_index <= b_index

    def fits_either(self, a_index: int, b_index: int) -> bool:
        return self.fits_direct(a_index, b_index) or self.fits_swapped(
            a_index, b_index
        )


@dataclass(frozen=True)
class SelectedWitness:
    witness: WitnessRecord
    orientation: str
    reason: str


def ceil_index(value: float, scale: int) -> int:
    return math.ceil(value * scale - 1.0e-9)


def coordinate_to_index(value: float, scale: int) -> int:
    return int(round(value * scale))


def infer_scale(path: Path) -> int:
    with path.open(newline="") as stream:
        for raw in csv.DictReader(stream):
            a_index = int(raw["a_index"])
            a = float(raw["a"])
            if a_index > 0 and a > 0:
                return int(round(a_index / a))
    return 100


def read_atlas(path: Path) -> AtlasData:
    cells: dict[tuple[int, int], AtlasCell] = {}
    with path.open(newline="") as stream:
        for raw in csv.DictReader(stream):
            a_index = int(raw["a_index"])
            b_index = int(raw["b_index"])
            cells[(a_index, b_index)] = AtlasCell(
                a_index=a_index,
                b_index=b_index,
                a=float(raw["a"]),
                b=float(raw["b"]),
                lower=int(raw["lower"]),
                upper=int(raw["upper"]),
                lower_source=raw["lower_source"],
                upper_source=raw["upper_source"],
            )
    return AtlasData(path=path, scale=infer_scale(path), cells=cells)


def center_span(squares: list[dict[str, object]]) -> tuple[float, float]:
    xs = [float(square["x"]) for square in squares]
    ys = [float(square["y"]) for square in squares]
    return max(xs) - min(xs), max(ys) - min(ys)


def make_virtual_record(
    label: str,
    source: str,
    centers: list[tuple[float, float, float]],
    scale: int,
    count: int | None = None,
    lp_supported: bool = True,
) -> WitnessRecord | None:
    if count is not None:
        centers = centers[:count]
    if not centers:
        return None
    min_x = min(x for x, _, _ in centers)
    min_y = min(y for _, y, _ in centers)
    shifted = [(x - min_x, y - min_y, theta) for x, y, theta in centers]
    raw_squares: tuple[dict[str, object], ...] = tuple(
        {"x": x, "y": y, "theta": theta} for x, y, theta in shifted
    )
    span_width, span_height = center_span(list(raw_squares))
    return WitnessRecord(
        label=label,
        path=Path(label),
        n=len(raw_squares),
        declared_a=span_width,
        declared_b=span_height,
        span_width=span_width,
        span_height=span_height,
        width_index=ceil_index(span_width, scale),
        height_index=ceil_index(span_height, scale),
        source=source,
        valid=True,
        square_indices=tuple(range(len(raw_squares))),
        raw_squares=raw_squares,
        lp_supported=lp_supported,
        certificate=None,
    )


def make_dimension_record(
    label: str,
    source: str,
    count: int,
    span_width: float,
    span_height: float,
    scale: int,
) -> WitnessRecord | None:
    if count <= 0:
        return None
    centers = [(0.0, 0.0, 0.0)]
    if count > 1:
        centers.append((span_width, span_height, 0.0))
    for index in range(max(0, count - 2)):
        fraction = (index + 1) / (count - 1)
        centers.append((fraction * span_width, fraction * span_height, 0.0))
    record = make_virtual_record(
        label,
        source,
        centers,
        scale,
        count=count,
        lp_supported=False,
    )
    if record is None:
        return None
    return WitnessRecord(
        label=record.label,
        path=record.path,
        n=record.n,
        declared_a=span_width,
        declared_b=span_height,
        span_width=span_width,
        span_height=span_height,
        width_index=ceil_index(span_width, scale),
        height_index=ceil_index(span_height, scale),
        source=source,
        valid=True,
        square_indices=record.square_indices,
        raw_squares=record.raw_squares,
        lp_supported=False,
        certificate=None,
    )
