#!/usr/bin/env python3
"""Check the exact transmitted-path local countermodel for the s(17) study.

The configuration is deliberately *not* a packing.  It consists of

* five mutually disjoint 45-degree squares forming an exact transmitted
  path;
* six individually contained squares above that path; and
* their six reflections below the path.

Every non-path square is disjoint from the whole path, the upper and lower
families are mutually disjoint, every pair of inscribed axis-parallel cores
is disjoint, and all center distances are at least one.  Only five pairs
inside each six-square side family overlap.  Neither endpoint of the path
has a valid separating axis in either dominant-coordinate outward wedge.

All checks use exact SymPy algebraic numbers.  This is a negative local
certificate, not a packing witness and not an atlas bound source.
"""

from __future__ import annotations

from dataclasses import dataclass
from functools import lru_cache

import sympy as sp


ZERO = sp.Integer(0)
ONE = sp.Integer(1)
HALF = sp.Rational(1, 2)
L = sp.Rational(23, 5)
SQRT2 = sp.sqrt(2)
W = SQRT2 / 2
DELTA = W - HALF
RHO = sp.sqrt(1 - DELTA**2)
T = L / 2 - 2 * W
X = HALF + RHO
Y = L - W


@dataclass(frozen=True)
class Square:
    name: str
    x: sp.Expr
    y: sp.Expr
    frame: str  # "axis" or "diag"

    @property
    def axes(self) -> tuple[tuple[sp.Expr, sp.Expr], ...]:
        if self.frame == "axis":
            return ((ONE, ZERO), (ZERO, ONE))
        if self.frame == "diag":
            return ((W, W), (-W, W))
        raise AssertionError(f"unknown frame {self.frame!r}")

    @property
    def wall_support(self) -> sp.Expr:
        return HALF if self.frame == "axis" else W

    @property
    def core_side(self) -> sp.Expr:
        return ONE if self.frame == "axis" else W


@lru_cache(maxsize=None)
def exact_sign(value: sp.Expr) -> int:
    """Return the rigorously simplified sign of a real algebraic value."""

    value = sp.simplify(value)
    if value == 0 or value.is_zero is True:
        return 0
    if value.is_positive is True:
        return 1
    if value.is_negative is True:
        return -1
    if sp.simplify(value > 0) is sp.true:
        return 1
    if sp.simplify(value < 0) is sp.true:
        return -1
    raise AssertionError(f"SymPy did not determine the sign of {value}")


@lru_cache(maxsize=None)
def abs_exact(value: sp.Expr) -> sp.Expr:
    sign = exact_sign(value)
    return value if sign >= 0 else -value


@lru_cache(maxsize=None)
def dot(dx: sp.Expr, dy: sp.Expr, axis: tuple[sp.Expr, sp.Expr]) -> sp.Expr:
    return sp.expand(dx * axis[0] + dy * axis[1])


@lru_cache(maxsize=None)
def support(square: Square, axis: tuple[sp.Expr, sp.Expr]) -> sp.Expr:
    u, v = square.axes
    return sp.simplify(
        (abs_exact(dot(*u, axis)) + abs_exact(dot(*v, axis))) / 2
    )


@lru_cache(maxsize=None)
def axis_margin(a: Square, b: Square, axis: tuple[sp.Expr, sp.Expr]) -> sp.Expr:
    dx, dy = b.x - a.x, b.y - a.y
    return sp.simplify(
        abs_exact(dot(dx, dy, axis)) - support(a, axis) - support(b, axis)
    )


@lru_cache(maxsize=None)
def sat_margin(a: Square, b: Square) -> sp.Expr:
    margins = [axis_margin(a, b, axis) for axis in (*a.axes, *b.axes)]
    best = margins[0]
    for margin in margins[1:]:
        if exact_sign(margin - best) > 0:
            best = margin
    return sp.simplify(best)


@lru_cache(maxsize=None)
def center_margin_squared(a: Square, b: Square) -> sp.Expr:
    return sp.simplify((b.x - a.x) ** 2 + (b.y - a.y) ** 2 - 1)


@lru_cache(maxsize=None)
def core_margin(a: Square, b: Square, coordinate: int | None = None) -> sp.Expr:
    half_sum = (a.core_side + b.core_side) / 2
    mx = abs_exact(b.x - a.x) - half_sum
    my = abs_exact(b.y - a.y) - half_sum
    if coordinate == 0:
        return sp.simplify(mx)
    if coordinate == 1:
        return sp.simplify(my)
    return sp.simplify(mx if exact_sign(mx - my) >= 0 else my)


def reflected(square: Square) -> Square:
    return Square(f"D{square.name[1:]}", square.y, square.x, square.frame)


PATH = tuple(
    Square(f"P{k}", T + k * W, T + k * W, "diag") for k in range(5)
)
UPPER = (
    Square("U0", HALF, sp.Rational(31, 10), "axis"),
    Square("U1", HALF, sp.Rational(41, 10), "axis"),
    Square("U2", X, Y, "diag"),
    Square("U3", X, Y - 1, "diag"),
    Square("U4", W, sp.Rational(31, 10) - RHO, "diag"),
    Square("U5", X + 1, Y, "diag"),
)
LOWER = tuple(reflected(square) for square in UPPER)
SQUARES = PATH + UPPER + LOWER

EXPECTED_CONFLICTS = {
    frozenset(("U0", "U3")),
    frozenset(("U0", "U4")),
    frozenset(("U1", "U2")),
    frozenset(("U2", "U3")),
    frozenset(("U2", "U5")),
    frozenset(("D0", "D3")),
    frozenset(("D0", "D4")),
    frozenset(("D1", "D2")),
    frozenset(("D2", "D3")),
    frozenset(("D2", "D5")),
}


def all_pairs():
    for i, a in enumerate(SQUARES):
        for b in SQUARES[i + 1 :]:
            yield a, b


def check_positive_path_clearance() -> sp.Expr:
    epsilon = sp.simplify(sp.Rational(31, 10) - 3 * W - RHO)
    assert exact_sign(epsilon) > 0
    # The only non-obvious radical comparison has an integer Pell residue.
    residue = 693**2 - 2 * 490**2
    assert residue == 49
    return epsilon


def check_containment() -> None:
    for square in SQUARES:
        h = square.wall_support
        for margin in (square.x - h, L - h - square.x, square.y - h, L - h - square.y):
            assert exact_sign(margin) >= 0, (square.name, margin)


def check_centers_and_cores() -> None:
    for a, b in all_pairs():
        assert exact_sign(center_margin_squared(a, b)) >= 0, (a.name, b.name)
        assert exact_sign(core_margin(a, b)) >= 0, (a.name, b.name)


@lru_cache(maxsize=None)
def interval_precedes(a: Square, b: Square, coordinate: int) -> bool:
    ca = a.x if coordinate == 0 else a.y
    cb = b.x if coordinate == 0 else b.y
    return exact_sign(cb - b.core_side / 2 - ca - a.core_side / 2) >= 0


def longest_core_chain(coordinate: int) -> tuple[str, ...]:
    # Process by center coordinate so every possible predecessor has already
    # received its dynamic-programming chain.
    centers = [square.x if coordinate == 0 else square.y for square in SQUARES]
    order = sorted(range(len(SQUARES)), key=lambda i: float(sp.N(centers[i], 30)))
    best: tuple[int, ...] = ()
    dynamic: dict[int, tuple[int, ...]] = {}
    for j in order:
        previous = [
            dynamic[i] + (j,)
            for i in order
            if i in dynamic and interval_precedes(SQUARES[i], SQUARES[j], coordinate)
        ]
        dynamic[j] = max(previous, key=len) if previous else (j,)
        if len(dynamic[j]) > len(best):
            best = dynamic[j]
    return tuple(SQUARES[i].name for i in best)


def check_sat_classes() -> tuple[list[tuple[str, str, sp.Expr]], ...]:
    strict: list[tuple[str, str, sp.Expr]] = []
    touching: list[tuple[str, str, sp.Expr]] = []
    conflicts: list[tuple[str, str, sp.Expr]] = []
    for a, b in all_pairs():
        margin = sat_margin(a, b)
        row = (a.name, b.name, margin)
        sign = exact_sign(margin)
        if sign > 0:
            strict.append(row)
        elif sign == 0:
            touching.append(row)
        else:
            conflicts.append(row)
    found = {frozenset((a, b)) for a, b, _ in conflicts}
    assert found == EXPECTED_CONFLICTS, (found, EXPECTED_CONFLICTS)
    assert len(strict) + len(touching) == 126
    assert len(conflicts) == 10
    return strict, touching, conflicts


def valid_signed_axes(endpoint: Square, other: Square):
    dx, dy = other.x - endpoint.x, other.y - endpoint.y
    seen: set[tuple[sp.Expr, sp.Expr]] = set()
    for axis in (*endpoint.axes, *other.axes):
        projection = sp.simplify(dot(dx, dy, axis))
        signed = axis if exact_sign(projection) >= 0 else (-axis[0], -axis[1])
        signed = (sp.simplify(signed[0]), sp.simplify(signed[1]))
        if signed in seen:
            continue
        seen.add(signed)
        threshold = support(endpoint, signed) + support(other, signed)
        if exact_sign(abs_exact(projection) - threshold) >= 0:
            yield signed


def check_no_companion() -> None:
    left, right = PATH[0], PATH[-1]
    for endpoint in (left, right):
        for other in SQUARES:
            if other == endpoint:
                continue
            for nx, ny in valid_signed_axes(endpoint, other):
                if endpoint == right:
                    # At +u=(1,1)/sqrt(2), the two possible dominant-axis
                    # wedges together are the closed first quadrant.
                    assert not (exact_sign(nx) >= 0 and exact_sign(ny) >= 0), (
                        endpoint.name,
                        other.name,
                        (nx, ny),
                    )
                else:
                    # Reversing the path gives the two third-quadrant wedges.
                    assert not (exact_sign(nx) <= 0 and exact_sign(ny) <= 0), (
                        endpoint.name,
                        other.name,
                        (nx, ny),
                    )


def short(value: sp.Expr) -> str:
    return f"{sp.simplify(value)} = {float(sp.N(value, 16)):.12f}"


def main() -> None:
    epsilon = check_positive_path_clearance()
    check_containment()
    check_centers_and_cores()
    x_chain = longest_core_chain(0)
    y_chain = longest_core_chain(1)
    assert len(x_chain) == 5, x_chain
    assert len(y_chain) == 5, y_chain
    assert all(interval_precedes(PATH[i], PATH[i + 1], 0) for i in range(4))
    strict, touching, conflicts = check_sat_classes()
    check_no_companion()

    print("exact transmitted-path local countermodel: PASS")
    print(f"squares: {len(SQUARES)}; unordered pairs: {len(strict)+len(touching)+len(conflicts)}")
    print(f"strictly separated pairs: {len(strict)}")
    print(f"touching pairs: {len(touching)}")
    print(f"overlapping pairs: {len(conflicts)}")
    print(f"longest horizontal core chain ({len(x_chain)}): {' '.join(x_chain)}")
    print(f"longest vertical core chain ({len(y_chain)}): {' '.join(y_chain)}")
    print(f"strict path-clearance epsilon: {short(epsilon)}")
    print("overlap table (best SAT margin):")
    for a, b, margin in conflicts:
        print(f"  {a:>2}--{b:<2}  {short(margin)}")
    print("touching table (best SAT margin = 0):")
    for a, b, _ in touching:
        print(f"  {a:>2}--{b:<2}")
    print("endpoint outward-wedge companions: none")


if __name__ == "__main__":
    main()
