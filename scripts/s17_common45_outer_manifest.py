#!/usr/bin/env python3
"""Check proof-producing outer covers of the common-45 s(17) route chart.

The initial domain is the exact three-polytope chart at Green's endpoint.
Its fourteen canonical tetrahedra are built into this checker.  A manifest
may refine each tetrahedron only by exact edge splits, so coverage of a
parent by its two children is structural rather than numerical.

Terminal leaves reference an input and a certificate for
``certify-unavoidable``.  The checker binds both files by SHA-256 and checks,
with exact Q(sqrt(2)) arithmetic, that the input's four independent obstacle
boxes contain every common-45 route represented by the leaf simplex.  Proof
mode reruns every terminal with the interval verifier; the explicit
``--skip-terminal-replay`` option is only for construction diagnostics.

This first schema deliberately supports bare four-route terminals only.
Companion terminals need an additional universally quantified companion-
branch cover; treating a single favourable companion as existential would
be unsound.
"""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import subprocess
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
from typing import Any, Iterable, Sequence


ROOT = Path(__file__).resolve().parents[1]
MANIFEST_KIND = "s17_common45_outer_cover_v1"
CHART_SIGNS = {
    "+++": (1, 1, 1),
    "++-": (1, 1, -1),
    "+-+": (1, -1, 1),
}


def exact_fraction(value: Fraction | int | str) -> Fraction:
    if isinstance(value, Fraction):
        return value
    if isinstance(value, bool):
        raise TypeError("booleans are not exact numbers")
    if isinstance(value, int):
        return Fraction(value)
    if not isinstance(value, str):
        raise TypeError(
            f"expected an integer or decimal/rational string, got {type(value).__name__}"
        )
    return Fraction(value)


@dataclass(frozen=True)
class Qsqrt2:
    """An exact element ``rational + sqrt2 * sqrt(2)``."""

    rational: Fraction = Fraction()
    sqrt2: Fraction = Fraction()

    @classmethod
    def coerce(cls, value: Qsqrt2 | Fraction | int | str) -> Qsqrt2:
        if isinstance(value, cls):
            return value
        return cls(exact_fraction(value))

    def __add__(self, other: Qsqrt2 | Fraction | int | str) -> Qsqrt2:
        right = self.coerce(other)
        return Qsqrt2(self.rational + right.rational, self.sqrt2 + right.sqrt2)

    __radd__ = __add__

    def __neg__(self) -> Qsqrt2:
        return Qsqrt2(-self.rational, -self.sqrt2)

    def __sub__(self, other: Qsqrt2 | Fraction | int | str) -> Qsqrt2:
        return self + (-self.coerce(other))

    def __rsub__(self, other: Qsqrt2 | Fraction | int | str) -> Qsqrt2:
        return self.coerce(other) - self

    def __mul__(self, other: Qsqrt2 | Fraction | int | str) -> Qsqrt2:
        right = self.coerce(other)
        return Qsqrt2(
            self.rational * right.rational + 2 * self.sqrt2 * right.sqrt2,
            self.rational * right.sqrt2 + self.sqrt2 * right.rational,
        )

    __rmul__ = __mul__

    def __truediv__(self, other: Fraction | int | str) -> Qsqrt2:
        divisor = exact_fraction(other)
        if divisor == 0:
            raise ZeroDivisionError
        return Qsqrt2(self.rational / divisor, self.sqrt2 / divisor)

    def sign(self) -> int:
        """Return the exact sign, using irrationality of sqrt(2)."""

        a, b = self.rational, self.sqrt2
        if b == 0:
            return (a > 0) - (a < 0)
        if a == 0 or (a > 0) == (b > 0):
            return (b > 0) - (b < 0)
        if a > 0:  # a - |b| sqrt(2)
            comparison = a * a - 2 * b * b
            return (comparison > 0) - (comparison < 0)
        comparison = 2 * b * b - a * a  # b sqrt(2) - |a|
        return (comparison > 0) - (comparison < 0)

    def __lt__(self, other: Qsqrt2 | Fraction | int | str) -> bool:
        return (self - other).sign() < 0

    def __le__(self, other: Qsqrt2 | Fraction | int | str) -> bool:
        return (self - other).sign() <= 0

    def __gt__(self, other: Qsqrt2 | Fraction | int | str) -> bool:
        return (self - other).sign() > 0

    def __ge__(self, other: Qsqrt2 | Fraction | int | str) -> bool:
        return (self - other).sign() >= 0

    def __abs__(self) -> Qsqrt2:
        return self if self.sign() >= 0 else -self

    def as_pair(self) -> list[str]:
        return [str(self.rational), str(self.sqrt2)]


ZERO = Qsqrt2()
ONE = Qsqrt2(Fraction(1))
SQRT2 = Qsqrt2(Fraction(), Fraction(1))
RHO = SQRT2 / 2
L0 = Qsqrt2(Fraction(19, 17), Fraction(40, 17))
W = Qsqrt2(Fraction(23, 17), Fraction(19, 34))
ETA = Qsqrt2(Fraction(28, 17), Fraction(-19, 34))
H = W - ETA

Point3 = tuple[Qsqrt2, Qsqrt2, Qsqrt2]
Simplex = tuple[Point3, Point3, Point3, Point3]


def q(value: Fraction | int | str) -> Qsqrt2:
    return Qsqrt2(exact_fraction(value))


def point(x: Qsqrt2 | int, y: Qsqrt2 | int, z: Qsqrt2 | int) -> Point3:
    return (Qsqrt2.coerce(x), Qsqrt2.coerce(y), Qsqrt2.coerce(z))


CHART_VERTICES: dict[str, tuple[Point3, ...]] = {
    "+++": (
        point(0, 0, 0),
        point(0, 0, H),
        point(0, ETA, 0),
        point(0, ETA, H),
        point(ETA, 0, 0),
        point(ETA, 0, H),
    ),
    "++-": (
        point(0, 0, ETA),
        point(0, 0, W),
        point(0, ETA / 2, 0),
        point(0, ETA, 0),
        point(0, ETA, H),
        point(ETA / 2, 0, 0),
        point(ETA, 0, 0),
        point(ETA, 0, H),
    ),
    "+-+": (
        point(0, 0, 0),
        point(0, 0, H),
        point(0, ETA / 2, W),
        point(0, ETA, ETA),
        point(0, ETA, W),
        point(ETA / 2, ETA / 2, 0),
        point(ETA, 0, 0),
        point(ETA, 0, H),
    ),
}

TETRAHEDRA: dict[str, tuple[tuple[int, int, int, int], ...]] = {
    "+++": ((0, 1, 3, 5), (0, 2, 3, 5), (0, 2, 4, 5)),
    "++-": ((0, 1, 4, 7), (0, 2, 3, 5), (0, 3, 4, 7), (0, 3, 5, 6), (0, 3, 6, 7)),
    "+-+": (
        (0, 1, 3, 5),
        (0, 1, 5, 6),
        (1, 2, 4, 7),
        (1, 3, 4, 7),
        (1, 3, 5, 7),
        (1, 5, 6, 7),
    ),
}


def vector_sub(left: Point3, right: Point3) -> Point3:
    return tuple(a - b for a, b in zip(left, right, strict=True))  # type: ignore[return-value]


def dot(left: Point3, right: Point3) -> Qsqrt2:
    return sum((a * b for a, b in zip(left, right, strict=True)), ZERO)


def cross(left: Point3, right: Point3) -> Point3:
    return (
        left[1] * right[2] - left[2] * right[1],
        left[2] * right[0] - left[0] * right[2],
        left[0] * right[1] - left[1] * right[0],
    )


def determinant(columns: Sequence[Point3]) -> Qsqrt2:
    first, second, third = columns
    return dot(first, cross(second, third))


def six_volume(simplex: Simplex) -> Qsqrt2:
    return abs(
        determinant(tuple(vector_sub(vertex, simplex[0]) for vertex in simplex[1:]))
    )


def simplex_for(chart: str, index: int) -> Simplex:
    vertices = CHART_VERTICES[chart]
    return tuple(vertices[item] for item in TETRAHEDRA[chart][index])  # type: ignore[return-value]


def chart_slacks(chart: str, vertex: Point3) -> tuple[Qsqrt2, ...]:
    x, y, z = vertex
    common = (x, y, ETA - x - y, z)
    if chart == "+++":
        return (*common, H - z)
    if chart == "++-":
        return (*common, z + 2 * x + 2 * y - ETA, W - z - x - y)
    if chart == "+-+":
        return (*common, z + x - y, W - z - x, H - z + 2 * y)
    raise AssertionError(f"unknown chart {chart}")


def edge_vectors(simplex: Simplex) -> Iterable[Point3]:
    for first, second in itertools.combinations(simplex, 2):
        yield vector_sub(second, first)


def face_normals(simplex: Simplex) -> Iterable[Point3]:
    for indices in itertools.combinations(range(4), 3):
        first, second, third = (simplex[index] for index in indices)
        yield cross(vector_sub(second, first), vector_sub(third, first))


def zero_vector(vector: Point3) -> bool:
    return all(value == ZERO for value in vector)


def separated_tetrahedra(first: Simplex, second: Simplex) -> bool:
    """Exact separating-axis test for disjoint tetrahedron interiors."""

    axes = [*face_normals(first), *face_normals(second)]
    axes.extend(cross(a, b) for a in edge_vectors(first) for b in edge_vectors(second))
    for axis in axes:
        if zero_vector(axis):
            continue
        first_projection = [dot(axis, vertex) for vertex in first]
        second_projection = [dot(axis, vertex) for vertex in second]
        if max(first_projection) <= min(second_projection):
            return True
        if max(second_projection) <= min(first_projection):
            return True
    return False


def chart_volume(chart: str) -> Qsqrt2:
    if chart == "+++":
        return ETA * ETA * (3 - 2 * ETA) / 2
    if chart == "++-":
        return ETA * ETA * (12 - 7 * ETA) / 8
    if chart == "+-+":
        return ETA * ETA * (9 - 5 * ETA) / 6
    raise AssertionError(f"unknown chart {chart}")


def validate_initial_cover() -> dict[str, int]:
    """Prove the canonical tetrahedra cover each exact chart polytope."""

    for chart, tetrahedra in TETRAHEDRA.items():
        simplices = [simplex_for(chart, index) for index in range(len(tetrahedra))]
        for simplex in simplices:
            if six_volume(simplex).sign() <= 0:
                raise AssertionError(f"{chart}: degenerate canonical tetrahedron")
            for vertex in simplex:
                if any(slack.sign() < 0 for slack in chart_slacks(chart, vertex)):
                    raise AssertionError(f"{chart}: tetrahedron vertex outside chart")
        for first, second in itertools.combinations(simplices, 2):
            if not separated_tetrahedra(first, second):
                raise AssertionError(
                    f"{chart}: canonical tetrahedron interiors overlap"
                )
        volume = sum((six_volume(simplex) for simplex in simplices), ZERO) / 6
        if volume != chart_volume(chart):
            raise AssertionError(
                f"{chart}: tetrahedron volume {volume.as_pair()} does not equal chart volume"
            )
    return {chart: len(tetrahedra) for chart, tetrahedra in TETRAHEDRA.items()}


def split_simplex(
    simplex: Simplex, edge: Sequence[int], ratio: Fraction
) -> tuple[Simplex, Simplex]:
    if len(edge) != 2:
        raise AssertionError("split edge must contain two vertex indices")
    first, second = (int(value) for value in edge)
    if not (0 <= first < second < 4):
        raise AssertionError("split edge must satisfy 0 <= first < second < 4")
    if not (0 < ratio < 1):
        raise AssertionError("split ratio must lie strictly between zero and one")
    cut = tuple(
        (1 - ratio) * simplex[first][coordinate] + ratio * simplex[second][coordinate]
        for coordinate in range(3)
    )
    left, right = list(simplex), list(simplex)
    left[second] = cut  # side incident with ``first``
    right[first] = cut  # side incident with ``second``
    return tuple(left), tuple(right)  # type: ignore[return-value]


def route_centers(chart: str, parameters: Point3) -> tuple[tuple[Qsqrt2, Qsqrt2], ...]:
    x, y, z = parameters
    signs = CHART_SIGNS[chart]
    a = (x, y, ETA - x - y)
    cumulative_a = ZERO
    cumulative_s = ZERO
    centers: list[tuple[Qsqrt2, Qsqrt2]] = []
    for index in range(4):
        centers.append(
            (
                RHO + SQRT2 * (index - cumulative_a),
                RHO + SQRT2 * (z + cumulative_s),
            )
        )
        if index < 3:
            cumulative_a += a[index]
            cumulative_s += signs[index] * a[index]
    return tuple(centers)


def affine_route_ranges(
    chart: str, simplex: Simplex
) -> tuple[tuple[Qsqrt2, Qsqrt2, Qsqrt2, Qsqrt2], ...]:
    at_vertices = [route_centers(chart, vertex) for vertex in simplex]
    result = []
    for obstacle_index in range(4):
        xs = [centers[obstacle_index][0] for centers in at_vertices]
        ys = [centers[obstacle_index][1] for centers in at_vertices]
        result.append((min(xs), max(xs), min(ys), max(ys)))
    return tuple(result)


def arctan_interval(reciprocal: int, term_count: int = 32) -> tuple[Fraction, Fraction]:
    """Alternating-series enclosure for atan(1 / reciprocal)."""

    x = Fraction(1, reciprocal)
    total = Fraction()
    for index in range(term_count):
        term = x ** (2 * index + 1) / (2 * index + 1)
        total += term if index % 2 == 0 else -term
    next_term = x ** (2 * term_count + 1) / (2 * term_count + 1)
    if term_count % 2 == 0:
        return total, total + next_term
    return total - next_term, total


def pi_over_four_interval() -> tuple[Fraction, Fraction]:
    """A rational Machin enclosure of pi/4 narrower than 10^-40."""

    five_low, five_high = arctan_interval(5)
    two39_low, two39_high = arctan_interval(239)
    return 4 * five_low - two39_high, 4 * five_high - two39_low


def load_json(path: Path) -> Any:
    return json.loads(path.read_text(), parse_float=str, parse_int=str)


def decimal(mapping: dict[str, Any], key: str, default: str = "0") -> Fraction:
    return exact_fraction(mapping.get(key, default))


def required_decimal(mapping: dict[str, Any], key: str, context: str) -> Fraction:
    if key not in mapping:
        raise AssertionError(f"{context}.{key} is missing")
    return exact_fraction(mapping[key])


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def repo_path(text: Any, field: str) -> Path:
    if not isinstance(text, str) or not text:
        raise AssertionError(f"{field} must be a nonempty repository-relative path")
    relative = Path(text)
    if relative.is_absolute() or ".." in relative.parts:
        raise AssertionError(f"{field} must stay within the repository")
    return ROOT / relative


def verify_route_enclosure(
    chart: str, simplex: Simplex, input_data: dict[str, Any]
) -> None:
    obstacles = input_data.get("axis_aligned_unit_square_obstacles")
    if not isinstance(obstacles, list) or len(obstacles) != 4:
        raise AssertionError("a bare-route terminal must have exactly four obstacles")
    global_center_radius = decimal(input_data, "obstacle_center_linf_radius")
    global_angle_radius = decimal(input_data, "obstacle_angle_radius")
    if global_center_radius < 0 or global_angle_radius < 0:
        raise AssertionError("global obstacle radii must be nonnegative")
    pi_low, pi_high = pi_over_four_interval()
    for index, (bounds, obstacle) in enumerate(
        zip(affine_route_ranges(chart, simplex), obstacles, strict=True)
    ):
        if not isinstance(obstacle, dict):
            raise AssertionError(f"obstacle {index} must be an object")
        nominal_x = required_decimal(obstacle, "x", f"obstacle {index}")
        nominal_y = required_decimal(obstacle, "y", f"obstacle {index}")
        radius_x = global_center_radius + decimal(obstacle, "center_x_radius")
        radius_y = global_center_radius + decimal(obstacle, "center_y_radius")
        angle = required_decimal(obstacle, "theta", f"obstacle {index}")
        angle_radius = global_angle_radius + decimal(obstacle, "angle_radius")
        if min(radius_x, radius_y, angle_radius) < 0:
            raise AssertionError(f"obstacle {index} has a negative radius")
        x_low, x_high, y_low, y_high = bounds
        if not (q(nominal_x - radius_x) <= x_low and x_high <= q(nominal_x + radius_x)):
            raise AssertionError(
                f"obstacle {index} x box does not enclose the route simplex"
            )
        if not (q(nominal_y - radius_y) <= y_low and y_high <= q(nominal_y + radius_y)):
            raise AssertionError(
                f"obstacle {index} y box does not enclose the route simplex"
            )
        if not (angle - angle_radius <= pi_low and pi_high <= angle + angle_radius):
            raise AssertionError(f"obstacle {index} angle box does not contain pi/4")


def verify_terminal(
    chart: str,
    simplex: Simplex,
    terminal: dict[str, Any],
    replay: bool,
    certifier: Path,
) -> None:
    if terminal.get("kind") != "bare_route":
        raise AssertionError("schema v1 supports only kind=bare_route terminals")
    input_path = repo_path(terminal.get("input"), "terminal.input")
    certificate_path = repo_path(terminal.get("certificate"), "terminal.certificate")
    if not input_path.is_file() or not certificate_path.is_file():
        raise AssertionError("terminal input and certificate must both exist")
    for path, field in (
        (input_path, "input_sha256"),
        (certificate_path, "certificate_sha256"),
    ):
        expected = terminal.get(field)
        if not isinstance(expected, str) or sha256(path) != expected:
            raise AssertionError(
                f"terminal {field} does not match {path.relative_to(ROOT)}"
            )

    input_data = load_json(input_path)
    certificate = load_json(certificate_path)
    if not isinstance(input_data, dict) or not isinstance(certificate, dict):
        raise AssertionError("terminal files must contain JSON objects")
    if certificate.get("certificate_kind") != "conditional_unavoidable_set_v1":
        raise AssertionError(
            "terminal certificate must be conditional_unavoidable_set_v1"
        )
    if certificate.get("valid") is not True:
        raise AssertionError("terminal certificate is not marked valid")
    if certificate.get("input") != str(input_path.relative_to(ROOT)):
        raise AssertionError("certificate input path does not match terminal input")
    if certificate.get("source") != input_data.get("source"):
        raise AssertionError("certificate source does not match terminal input")
    input_a = required_decimal(input_data, "a", "terminal input")
    input_b = required_decimal(input_data, "b", "terminal input")
    if exact_fraction(certificate.get("a")) != input_a:
        raise AssertionError("certificate a does not match terminal input")
    if exact_fraction(certificate.get("b")) != input_b:
        raise AssertionError("certificate b does not match terminal input")
    if q(input_a) < L0 or q(input_b) < L0:
        raise AssertionError(
            "terminal verifier rectangle does not contain the L0 square"
        )
    points = input_data.get("points")
    obstacles = input_data.get("axis_aligned_unit_square_obstacles")
    if not isinstance(points, list) or len(points) > 12:
        raise AssertionError("bare route terminal must use at most twelve points")
    if not isinstance(obstacles, list):
        raise AssertionError("terminal obstacles are missing")
    for key, actual in (
        ("point_count", len(points)),
        ("upper_bound", len(points)),
        ("obstacle_count", len(obstacles)),
    ):
        if int(certificate.get(key, -1)) != actual:
            raise AssertionError(f"certificate {key} does not match terminal input")
    coverage = exact_fraction(certificate.get("coverage_half_width"))
    if not (0 < coverage < Fraction(1, 2)):
        raise AssertionError("terminal hits must be strict: coverage_half_width < 1/2")
    if any(
        certificate.get(key) is not None
        for key in ("y_minus_x_min", "halfplane_nx", "halfplane_ny", "halfplane_min")
    ):
        raise AssertionError(
            "bare route terminals may not restrict the outsider half-plane"
        )
    verify_route_enclosure(chart, simplex, input_data)

    if replay:
        if not certifier.is_file():
            raise AssertionError(f"certifier {certifier} is missing; run make rust")
        command = [
            str(certifier),
            str(input_path.relative_to(ROOT)),
            "--scale",
            str(certificate.get("scale", "100")),
            "--coverage-half-width",
            str(certificate["coverage_half_width"]),
            "--max-nodes",
            str(int(certificate.get("nodes", 0)) + 1000),
            "--max-depth",
            str(int(certificate.get("max_depth_seen", 0)) + 4),
        ]
        completed = subprocess.run(command, cwd=ROOT, text=True, capture_output=True)
        if completed.returncode != 0:
            message = (completed.stdout + completed.stderr).strip()
            raise AssertionError(f"terminal replay failed: {message}")


@dataclass
class CoverSummary:
    roots: int = 0
    splits: int = 0
    terminals: int = 0
    open_leaves: int = 0


def verify_tree(
    chart: str,
    simplex: Simplex,
    node: dict[str, Any],
    summary: CoverSummary,
    allow_open: bool,
    replay: bool,
    certifier: Path,
    depth: int = 0,
) -> None:
    if depth > 256:
        raise AssertionError("manifest tree exceeds depth 256")
    choices = [key for key in ("split", "terminal", "open") if key in node]
    if len(choices) != 1 or len(node) != 1:
        raise AssertionError(
            "each tree node must contain exactly one of split, terminal, or open"
        )
    choice = choices[0]
    if choice == "open":
        if not allow_open:
            raise AssertionError("manifest contains an unresolved open leaf")
        if not isinstance(node["open"], str) or not node["open"]:
            raise AssertionError("open leaf must contain a nonempty reason")
        summary.open_leaves += 1
        return
    if choice == "terminal":
        if not isinstance(node["terminal"], dict):
            raise AssertionError("terminal leaf must be an object")
        verify_terminal(chart, simplex, node["terminal"], replay, certifier)
        summary.terminals += 1
        return

    split = node["split"]
    if not isinstance(split, dict) or set(split) - {"edge", "ratio", "children"}:
        raise AssertionError(
            "split must contain only edge, optional ratio, and children"
        )
    ratio = exact_fraction(split.get("ratio", "1/2"))
    children = split.get("children")
    if (
        not isinstance(children, list)
        or len(children) != 2
        or not all(isinstance(child, dict) for child in children)
    ):
        raise AssertionError("split children must be a two-element object array")
    first, second = split_simplex(simplex, split.get("edge", []), ratio)
    summary.splits += 1
    verify_tree(
        chart, first, children[0], summary, allow_open, replay, certifier, depth + 1
    )
    verify_tree(
        chart, second, children[1], summary, allow_open, replay, certifier, depth + 1
    )


def verify_manifest(
    manifest: dict[str, Any],
    *,
    allow_open: bool = False,
    replay: bool = True,
    certifier: Path = ROOT / "target/release/certify-unavoidable",
) -> CoverSummary:
    validate_initial_cover()
    if manifest.get("manifest_kind") != MANIFEST_KIND:
        raise AssertionError(f"manifest_kind must be {MANIFEST_KIND}")
    roots = manifest.get("roots")
    if not isinstance(roots, list):
        raise AssertionError("manifest roots must be an array")
    expected = {
        (chart, index)
        for chart, tetrahedra in TETRAHEDRA.items()
        for index in range(len(tetrahedra))
    }
    seen: set[tuple[str, int]] = set()
    summary = CoverSummary()
    for root in roots:
        if not isinstance(root, dict) or set(root) != {"chart", "tetrahedron", "tree"}:
            raise AssertionError("each root must contain chart, tetrahedron, and tree")
        chart = root["chart"]
        index = int(root["tetrahedron"])
        key = (chart, index)
        if key not in expected or key in seen:
            raise AssertionError(f"unexpected or duplicate root {key}")
        if not isinstance(root["tree"], dict):
            raise AssertionError("root tree must be an object")
        seen.add(key)
        summary.roots += 1
        verify_tree(
            chart,
            simplex_for(chart, index),
            root["tree"],
            summary,
            allow_open,
            replay,
            certifier,
        )
    if seen != expected:
        missing = sorted(expected - seen)
        raise AssertionError(f"manifest is missing canonical roots {missing}")
    return summary


def initial_manifest() -> dict[str, Any]:
    return {
        "manifest_kind": MANIFEST_KIND,
        "roots": [
            {
                "chart": chart,
                "tetrahedron": index,
                "tree": {"open": "unresolved initial common-45 chart simplex"},
            }
            for chart, tetrahedra in TETRAHEDRA.items()
            for index in range(len(tetrahedra))
        ],
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    subparsers = parser.add_subparsers(required=True)
    initial = subparsers.add_parser(
        "initial", help="write the exact fourteen-root open manifest"
    )
    initial.add_argument("--out", type=Path, required=True)
    check = subparsers.add_parser("check", help="check an outer-cover manifest")
    check.add_argument("manifest", type=Path)
    check.add_argument("--allow-open", action="store_true")
    check.add_argument(
        "--skip-terminal-replay",
        action="store_true",
        help="construction diagnostic only; a closed proof must replay terminals",
    )
    check.add_argument(
        "--certifier", type=Path, default=ROOT / "target/release/certify-unavoidable"
    )
    args = parser.parse_args()

    if args.__dict__.get("out") is not None:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(json.dumps(initial_manifest(), indent=2) + "\n")
        summary = verify_manifest(initial_manifest(), allow_open=True)
        print(f"wrote {args.out}: roots={summary.roots} open={summary.open_leaves}")
        return

    manifest = load_json(args.manifest)
    if not isinstance(manifest, dict):
        raise SystemExit("manifest must contain a JSON object")
    summary = verify_manifest(
        manifest,
        allow_open=args.allow_open,
        replay=not args.skip_terminal_replay,
        certifier=args.certifier,
    )
    if summary.open_leaves:
        qualifier = "OPEN CONSTRUCTION MANIFEST (not a proof):"
    elif args.skip_terminal_replay:
        qualifier = "STRUCTURAL DIAGNOSTIC ONLY (terminal replay skipped):"
    else:
        qualifier = "valid common-45 outer cover:"
    print(
        f"{qualifier} roots={summary.roots} splits={summary.splits} "
        f"terminals={summary.terminals} open={summary.open_leaves}"
    )


if __name__ == "__main__":
    main()
