#!/usr/bin/env python3
"""Numerically inspect the finite-axis four-strip reduction.

This is a diagnostic for the transition upper-bound target in the N_max=3
chapter.  It does not read or update atlas inputs.
"""

from __future__ import annotations

import argparse
import itertools
import math
import random
from dataclasses import dataclass
from typing import Iterable


TAU = (math.sqrt(2.0) - 1.0) / 2.0
INV_SQRT2 = 1.0 / math.sqrt(2.0)
EPS = 1.0e-9
BRANCHES = ("LA", "LP", "RA", "RP")


@dataclass(frozen=True)
class CaseMinimum:
    value: float
    branches: tuple[str, str, str]
    vertex: tuple[int, int, int, int]
    angles: tuple[float, float, float, float]


@dataclass(frozen=True)
class EndpointMinimum:
    value: float
    alpha: float
    source: str


@dataclass(frozen=True)
class PrincipalEndpointReductionMinimum:
    value: float
    beta: float
    gamma: float
    left: EndpointMinimum
    right: EndpointMinimum


def branch_b(width: float, theta: float) -> float:
    s = math.sin(theta)
    c = math.cos(theta)
    return 2.0 * (1.0 - width * c) / s + (1.0 - width * s) / c


def transition_crossover_polynomial(tangent_cot: float) -> float:
    """Polynomial for equality of the diagonal and stationary B branches."""
    t = tangent_cot
    return 7.0 * t**6 - 3.0 * t**4 + 3.0 * t**3 - 9.0 * t * t + 3.0 * t + 1.0


def stationary_branch_width_height(tangent_cot: float) -> tuple[float, float]:
    """Return (w, h) on the stationary alternating scalar branch."""
    t = tangent_cot
    denominator = math.sqrt(1.0 + t * t) * (2.0 * t * t - 1.0)
    width = (2.0 * t**3 - 1.0) / denominator
    height = (2.0 * t**3 + 3.0 * t - 2.0) / denominator
    return width, height


def print_transition_branch_crossover() -> None:
    """Print the scalar branch crossover used to split proof diagnostics."""
    low = 0.8
    high = 0.9
    low_value = transition_crossover_polynomial(low)
    high_value = transition_crossover_polynomial(high)
    if low_value * high_value > 0.0:
        raise SystemExit("crossover bracket no longer contains a sign change")
    for _ in range(100):
        mid = 0.5 * (low + high)
        mid_value = transition_crossover_polynomial(mid)
        if low_value * mid_value <= 0.0:
            high = mid
            high_value = mid_value
        else:
            low = mid
            low_value = mid_value
    parameter = 0.5 * (low + high)
    width, height = stationary_branch_width_height(parameter)
    diagonal = math.sqrt(9.0 - width * width)
    print("transition scalar branch crossover")
    print("  polynomial: 7 t^6 - 3 t^4 + 3 t^3 - 9 t^2 + 3 t + 1")
    print(f"  t={parameter:.15f}")
    print(f"  w={width:.15f}")
    print(f"  stationary_height={height:.15f}")
    print(f"  diagonal_height={diagonal:.15f}")


def min_branch_b(width: float, samples: int) -> float:
    """Return a sampled-and-refined minimum of the B branch in Z_4."""
    points = []
    for index in range(samples + 1):
        theta = EPS + (math.pi / 2.0 - 2.0 * EPS) * index / samples
        points.append((theta, branch_b(width, theta)))

    intervals = []
    for index in range(1, samples):
        if points[index][1] <= points[index - 1][1] and points[index][1] <= points[index + 1][1]:
            intervals.append((points[index - 1][0], points[index + 1][0]))
    if not intervals:
        theta, _ = min(points, key=lambda item: item[1])
        step = (math.pi / 2.0 - 2.0 * EPS) / samples
        intervals.append((max(EPS, theta - step), min(math.pi / 2.0 - EPS, theta + step)))

    best = math.inf
    for lo, hi in intervals:
        best = min(best, golden_min(lambda theta: branch_b(width, theta), lo, hi)[0])
    return best


def z4(width: float, samples: int) -> float:
    return min(math.sqrt(9.0 - width * width), min_branch_b(width, samples))


def rho(left: float, right: float) -> float:
    delta = left - right
    return 0.5 * (1.0 + math.cos(delta) + abs(math.sin(delta)))


def principal_endpoint_gap(width: float, alpha: float, beta: float) -> float:
    denominator = math.sin(alpha)
    numerator = rho(alpha, beta) - width * math.cos(alpha)
    if denominator <= EPS:
        return math.inf if numerator > 0.0 else -math.inf
    return numerator / denominator


def principal_endpoint_candidates(width: float, beta: float) -> list[EndpointMinimum]:
    raw: list[tuple[float, str]] = [
        (beta, "same"),
        (math.pi / 2.0 - EPS, "pi_over_2"),
    ]
    for value, source, lower, upper in (
        (
            2.0 * width - math.cos(beta) - math.sin(beta),
            "stationary_le",
            EPS,
            beta,
        ),
        (
            2.0 * width - math.cos(beta) + math.sin(beta),
            "stationary_ge",
            beta,
            math.pi / 2.0 - EPS,
        ),
    ):
        if -1.0 <= value <= 1.0:
            alpha = math.acos(value)
            if lower - 1.0e-10 <= alpha <= upper + 1.0e-10:
                raw.append((min(max(alpha, EPS), math.pi / 2.0 - EPS), source))

    candidates = []
    seen = set()
    for alpha, source in raw:
        key = round(alpha, 12)
        if key in seen:
            continue
        seen.add(key)
        candidates.append(
            EndpointMinimum(principal_endpoint_gap(width, alpha, beta), alpha, source)
        )
    return sorted(candidates, key=lambda candidate: candidate.value)


def principal_endpoint_candidate_by_source(
    width: float, beta: float, source: str
) -> EndpointMinimum | None:
    for candidate in principal_endpoint_candidates(width, beta):
        if candidate.source == source:
            return candidate
    return None


def principal_endpoint_minimum(width: float, beta: float) -> EndpointMinimum:
    return principal_endpoint_candidates(width, beta)[0]


def principal_middle_gap(width: float, beta: float, gamma: float) -> float:
    denominator = math.cos(beta)
    numerator = rho(beta, gamma) - width * math.sin(beta)
    if denominator <= EPS:
        return math.inf if numerator > 0.0 else -math.inf
    return numerator / denominator


def principal_endpoint_reduction_value(
    width: float, beta: float, gamma: float
) -> PrincipalEndpointReductionMinimum:
    left = principal_endpoint_minimum(width, beta)
    right = principal_endpoint_minimum(width, gamma)
    value = left.value + principal_middle_gap(width, beta, gamma) + right.value
    return PrincipalEndpointReductionMinimum(value, beta, gamma, left, right)


def principal_candidate_pair_value(
    width: float, beta: float, gamma: float, left_source: str, right_source: str
) -> PrincipalEndpointReductionMinimum:
    left = principal_endpoint_candidate_by_source(width, beta, left_source)
    right = principal_endpoint_candidate_by_source(width, gamma, right_source)
    if left is None or right is None:
        return PrincipalEndpointReductionMinimum(
            math.inf,
            beta,
            gamma,
            EndpointMinimum(math.inf, math.nan, left_source),
            EndpointMinimum(math.inf, math.nan, right_source),
        )
    value = left.value + principal_middle_gap(width, beta, gamma) + right.value
    return PrincipalEndpointReductionMinimum(value, beta, gamma, left, right)


def same_surface_value(width: float, beta: float, gamma: float) -> float:
    return principal_candidate_pair_value(width, beta, gamma, "same", "same").value


def same_surface_piece_gradient(
    width: float, beta: float, gamma: float
) -> tuple[float, float] | None:
    """Exact gradient of the smooth off-diagonal pieces of same/same."""
    if abs(beta - gamma) <= 1.0e-8:
        return None
    sin_beta = math.sin(beta)
    cos_beta = math.cos(beta)
    sin_gamma = math.sin(gamma)
    cos_gamma = math.cos(gamma)
    if min(sin_beta, cos_beta, sin_gamma) <= EPS:
        return None

    distance = abs(gamma - beta)
    rho_value = 0.5 * (1.0 + math.cos(distance) + math.sin(distance))
    rho_prime = 0.5 * (math.cos(distance) - math.sin(distance))
    sign = 1.0 if gamma > beta else -1.0
    rho_beta = -sign * rho_prime
    rho_gamma = sign * rho_prime

    d_beta = (
        (width - cos_beta) / (sin_beta * sin_beta)
        + rho_beta / cos_beta
        + rho_value * sin_beta / (cos_beta * cos_beta)
        - width / (cos_beta * cos_beta)
    )
    d_gamma = (
        (width - cos_gamma) / (sin_gamma * sin_gamma)
        + rho_gamma / cos_beta
    )
    return d_beta, d_gamma


def same_surface_stationary_w_from_gamma(beta: float, gamma: float) -> float | None:
    """Return w forced by the gamma stationarity equation."""
    if abs(beta - gamma) <= 1.0e-8:
        return None
    sin_gamma = math.sin(gamma)
    cos_gamma = math.cos(gamma)
    cos_beta = math.cos(beta)
    if min(sin_gamma, cos_beta) <= EPS:
        return None
    distance = abs(gamma - beta)
    sign = 1.0 if gamma > beta else -1.0
    rho_prime = 0.5 * (math.cos(distance) - math.sin(distance))
    # 0 = (w - cos(gamma))/sin(gamma)^2 + sign*rho_prime/cos(beta)
    return cos_gamma - sign * rho_prime * sin_gamma * sin_gamma / cos_beta


def same_surface_eliminated_residual(beta: float, gamma: float) -> tuple[float, float] | None:
    """Return (w, beta-equation residual) after eliminating w."""
    width = same_surface_stationary_w_from_gamma(beta, gamma)
    if width is None:
        return None
    gradient = same_surface_piece_gradient(width, beta, gamma)
    if gradient is None:
        return None
    return width, gradient[0]


def gap_lower(width: float, dx: int, branch: str, left: float, right: float) -> float:
    support = rho(left, right)
    horizontal = width * dx
    if branch == "LA":
        denominator = math.sin(left)
        numerator = support - horizontal * math.cos(left)
    elif branch == "LP":
        denominator = math.cos(left)
        numerator = support + horizontal * math.sin(left)
    elif branch == "RA":
        denominator = math.sin(right)
        numerator = support - horizontal * math.cos(right)
    elif branch == "RP":
        denominator = math.cos(right)
        numerator = support + horizontal * math.sin(right)
    else:
        raise ValueError(branch)

    if denominator <= EPS:
        return math.inf if numerator > 0.0 else -math.inf
    return numerator / denominator


def lower_bound(
    width: float,
    branches: tuple[str, str, str],
    vertex: tuple[int, int, int, int],
    angles: tuple[float, float, float, float],
) -> float:
    total = 0.0
    for index, branch in enumerate(branches):
        total += gap_lower(
            width,
            vertex[index + 1] - vertex[index],
            branch,
            angles[index],
            angles[index + 1],
        )
    return total


def golden_min(function, lo: float, hi: float, iterations: int = 80) -> tuple[float, float]:
    inv_phi = (math.sqrt(5.0) - 1.0) / 2.0
    x1 = hi - inv_phi * (hi - lo)
    x2 = lo + inv_phi * (hi - lo)
    f1 = function(x1)
    f2 = function(x2)
    for _ in range(iterations):
        if f1 <= f2:
            hi = x2
            x2 = x1
            f2 = f1
            x1 = hi - inv_phi * (hi - lo)
            f1 = function(x1)
        else:
            lo = x1
            x1 = x2
            f1 = f2
            x2 = lo + inv_phi * (hi - lo)
            f2 = function(x2)
    if f1 <= f2:
        return f1, x1
    return f2, x2


def coordinate_descent(
    width: float,
    branches: tuple[str, str, str],
    vertex: tuple[int, int, int, int],
    start: tuple[float, float, float, float],
    sweeps: int,
) -> tuple[float, tuple[float, float, float, float]]:
    angles = list(start)
    best = lower_bound(width, branches, vertex, tuple(angles))
    for _ in range(sweeps):
        changed = False
        for index in range(4):
            old = angles[index]

            def objective(theta: float) -> float:
                angles[index] = theta
                return lower_bound(width, branches, vertex, tuple(angles))

            value, theta = golden_min(objective, EPS, math.pi / 2.0 - EPS)
            angles[index] = theta
            if value + 1.0e-10 < best:
                best = value
                changed = True
            else:
                angles[index] = old
        if not changed:
            break
    return best, tuple(angles)


def seed_angles(width: float, random_starts: int, rng: random.Random) -> Iterable[tuple[float, ...]]:
    grid = [
        math.pi / 12.0,
        math.pi / 8.0,
        math.pi / 6.0,
        math.pi / 5.0,
        math.pi / 4.0,
        3.0 * math.pi / 10.0,
        math.pi / 3.0,
    ]
    a_theta = math.acos(width / 3.0)
    b_theta = golden_min(lambda theta: branch_b(width, theta), EPS, math.pi / 2.0 - EPS)[1]
    for theta in [a_theta, b_theta, *grid]:
        yield (theta, theta, theta, theta)
    for theta0 in grid:
        for theta1 in grid:
            yield (theta0, theta1, theta0, theta1)
            yield (theta1, theta0, theta1, theta0)
    for _ in range(random_starts):
        yield tuple(rng.uniform(EPS, math.pi / 2.0 - EPS) for _ in range(4))


def minimize_case(
    width: float,
    branches: tuple[str, str, str],
    vertex: tuple[int, int, int, int],
    random_starts: int,
    sweeps: int,
    rng: random.Random,
) -> CaseMinimum:
    best_value = math.inf
    best_angles = (math.pi / 4.0,) * 4
    for start in seed_angles(width, random_starts, rng):
        value, angles = coordinate_descent(width, branches, vertex, start, sweeps)
        if value < best_value:
            best_value = value
            best_angles = angles
    return CaseMinimum(best_value, branches, vertex, best_angles)


def analyze_width(args: argparse.Namespace, width: float) -> None:
    rng = random.Random(args.seed)
    target = z4(width, args.z4_samples)
    results = []
    branch_choices = branch_choices_for_args(args)
    vertex_choices = vertex_choices_for_args(args)
    for branches in branch_choices:
        for vertex in vertex_choices:
            if args.lower_residual and not in_lower_residual_case(branches, vertex):
                continue
            results.append(
                minimize_case(width, branches, vertex, args.random_starts, args.sweeps, rng)
            )
    results.sort(key=lambda result: result.value)

    print(f"w={width:.12g}  Z4={target:.12g}")
    for result in results[: args.top]:
        gap = result.value - target
        angles = " ".join(f"{angle:.6f}" for angle in result.angles)
        print(
            f"  value={result.value:.12g}  gap={gap:+.3e}  "
            f"branches={''.join(result.branches)}  vertex={''.join(map(str, result.vertex))}  "
            f"angles={angles}"
        )


def analyze_common_angle_width(args: argparse.Namespace, width: float) -> None:
    target = z4(width, args.z4_samples)
    results = []
    branch_choices = branch_choices_for_args(args)
    vertex_choices = vertex_choices_for_args(args)

    for branches in branch_choices:
        for vertex in vertex_choices:
            if args.lower_residual and not in_lower_residual_case(branches, vertex):
                continue
            value, theta = golden_min(
                lambda angle: lower_bound(width, branches, vertex, (angle,) * 4),
                EPS,
                math.pi / 2.0 - EPS,
            )
            results.append(CaseMinimum(value, branches, vertex, (theta,) * 4))

    results.sort(key=lambda result: result.value)
    print(f"w={width:.12g}  Z4={target:.12g}  common-angle scan")
    for result in results[: args.top]:
        gap = result.value - target
        theta = result.angles[0]
        print(
            f"  value={result.value:.12g}  gap={gap:+.3e}  "
            f"branches={''.join(result.branches)}  vertex={''.join(map(str, result.vertex))}  "
            f"theta={theta:.6f}"
        )


def print_common_angle_forms() -> None:
    forms: dict[tuple[int, int, int], int] = {}
    for branches in itertools.product((0, 1), repeat=3):
        for vertex in itertools.product((0, 1), repeat=4):
            deltas = [vertex[index + 1] - vertex[index] for index in range(3)]
            k = sum(branches)
            alpha = sum(delta for branch, delta in zip(branches, deltas) if branch)
            beta = sum(delta for branch, delta in zip(branches, deltas) if not branch)
            forms[(k, alpha, beta)] = forms.get((k, alpha, beta), 0) + 1
    for k, alpha, beta in sorted(forms):
        count = forms[(k, alpha, beta)]
        print(f"k={k} alpha={alpha:+d} beta={beta:+d} multiplicity={count}")


def common_angle_form_value(
    width: float, k: int, alpha: int, beta: int, theta: float
) -> float:
    c = math.cos(theta)
    s = math.sin(theta)
    return (k - width * alpha * c) / s + (3 - k + width * beta * s) / c


def classify_common_angle_forms(args: argparse.Namespace, width: float) -> None:
    forms: dict[tuple[int, int, int], int] = {}
    for branches in itertools.product((0, 1), repeat=3):
        for vertex in itertools.product((0, 1), repeat=4):
            deltas = [vertex[index + 1] - vertex[index] for index in range(3)]
            k = sum(branches)
            alpha = sum(delta for branch, delta in zip(branches, deltas) if branch)
            beta = sum(delta for branch, delta in zip(branches, deltas) if not branch)
            forms[(k, alpha, beta)] = forms.get((k, alpha, beta), 0) + 1

    target = z4(width, args.z4_samples)
    rows = []
    for k, alpha, beta in forms:
        value, theta = golden_min(
            lambda angle: common_angle_form_value(width, k, alpha, beta, angle),
            EPS,
            math.pi / 2.0 - EPS,
        )
        rows.append((value - target, value, theta, k, alpha, beta, forms[(k, alpha, beta)]))
    rows.sort()
    print(f"w={width:.12g}  Z4={target:.12g}  common-angle form minima")
    for gap, value, theta, k, alpha, beta, count in rows[: args.top]:
        print(
            f"  value={value:.12g}  gap={gap:+.3e}  theta={theta:.6f}  "
            f"k={k} alpha={alpha:+d} beta={beta:+d} multiplicity={count}"
        )


def compare_full_and_common_angle(args: argparse.Namespace, width: float) -> None:
    rng = random.Random(args.seed)
    target = z4(width, args.z4_samples)
    branch_choices = branch_choices_for_args(args)
    vertex_choices = vertex_choices_for_args(args)

    rows = []
    for branches in branch_choices:
        for vertex in vertex_choices:
            if args.lower_residual and not in_lower_residual_case(branches, vertex):
                continue
            common_value, common_theta = golden_min(
                lambda angle: lower_bound(width, branches, vertex, (angle,) * 4),
                EPS,
                math.pi / 2.0 - EPS,
            )
            full = minimize_case(
                width,
                branches,
                vertex,
                args.random_starts,
                args.sweeps,
                rng,
            )
            if common_value < full.value:
                full = CaseMinimum(
                    common_value, branches, vertex, (common_theta,) * 4
                )
            improvement = common_value - full.value
            rows.append((improvement, full, common_value, common_theta))
    if args.sort_by == "full-gap":
        rows.sort(key=lambda row: row[1].value - target)
    elif args.sort_by == "common-gap":
        rows.sort(key=lambda row: row[2] - target)
    else:
        rows.sort(reverse=True, key=lambda row: row[0])

    print(f"w={width:.12g}  Z4={target:.12g}  full-vs-common")
    for improvement, full, common_value, common_theta in rows[: args.top]:
        full_gap = full.value - target
        common_gap = common_value - target
        angles = " ".join(f"{angle:.6f}" for angle in full.angles)
        print(
            f"  improvement={improvement:.3e}  full_gap={full_gap:+.3e}  "
            f"common_gap={common_gap:+.3e}  branches={''.join(full.branches)}  "
            f"vertex={''.join(map(str, full.vertex))}  common_theta={common_theta:.6f}  "
            f"full_angles={angles}"
        )


def parse_endpoint_pattern(text: str) -> tuple[float | None, ...]:
    if len(text) != 4 or any(char not in "01xX." for char in text):
        raise SystemExit(
            "--endpoint-pattern must have four characters from 0, 1, x; "
            "use 0 for angle 0, 1 for pi/2, and x for free"
        )
    result = []
    for char in text:
        if char == "0":
            result.append(EPS)
        elif char == "1":
            result.append(math.pi / 2.0 - EPS)
        else:
            result.append(None)
    return tuple(result)


def minimize_endpoint_pattern(
    width: float,
    branches: tuple[str, str, str],
    vertex: tuple[int, int, int, int],
    pattern: tuple[float | None, ...],
) -> CaseMinimum:
    free = [index for index, value in enumerate(pattern) if value is None]
    if not free:
        angles = tuple(value for value in pattern if value is not None)
        return CaseMinimum(lower_bound(width, branches, vertex, angles), branches, vertex, angles)

    def build_angles(values: tuple[float, ...]) -> tuple[float, float, float, float]:
        angles = list(pattern)
        for index, value in zip(free, values):
            angles[index] = value
        return tuple(angle if angle is not None else EPS for angle in angles)

    best_value = math.inf
    best_angles = build_angles((math.pi / 4.0,) * len(free))
    seeds = [math.pi / 12.0, math.pi / 6.0, math.pi / 4.0, math.pi / 3.0, 5.0 * math.pi / 12.0]
    for start in itertools.product(seeds, repeat=len(free)):
        angles = list(build_angles(start))
        value = lower_bound(width, branches, vertex, tuple(angles))
        for _ in range(4):
            changed = False
            for free_index in free:
                old = angles[free_index]

                def objective(theta: float) -> float:
                    angles[free_index] = theta
                    return lower_bound(width, branches, vertex, tuple(angles))

                candidate, theta = golden_min(objective, EPS, math.pi / 2.0 - EPS)
                if candidate + 1.0e-10 < value:
                    value = candidate
                    angles[free_index] = theta
                    changed = True
                else:
                    angles[free_index] = old
            if not changed:
                break
        if value < best_value:
            best_value = value
            best_angles = tuple(angles)
    return CaseMinimum(best_value, branches, vertex, best_angles)


def analyze_endpoint_pattern(args: argparse.Namespace, width: float) -> None:
    if not args.endpoint_pattern:
        raise SystemExit("--endpoint-pattern is required with --analyze-endpoint-pattern")
    pattern = parse_endpoint_pattern(args.endpoint_pattern)
    target = z4(width, args.z4_samples)
    branch_choices = branch_choices_for_args(args)
    vertex_choices = vertex_choices_for_args(args)

    rows = []
    for branches in branch_choices:
        for vertex in vertex_choices:
            if args.lower_residual and not in_lower_residual_case(branches, vertex):
                continue
            rows.append(minimize_endpoint_pattern(width, branches, vertex, pattern))
    rows.sort(key=lambda row: row.value)
    print(
        f"w={width:.12g}  Z4={target:.12g}  endpoint-pattern={args.endpoint_pattern}"
    )
    for result in rows[: args.top]:
        gap = result.value - target
        angles = " ".join(f"{angle:.6f}" for angle in result.angles)
        print(
            f"  value={result.value:.12g}  gap={gap:+.3e}  "
            f"branches={''.join(result.branches)}  vertex={''.join(map(str, result.vertex))}  "
            f"angles={angles}"
        )


def endpoint_patterns_with_count(count: int) -> list[str]:
    patterns = []
    for endpoint_positions in itertools.combinations(range(4), count):
        for endpoint_values in itertools.product("01", repeat=count):
            chars = ["x"] * 4
            for position, value in zip(endpoint_positions, endpoint_values):
                chars[position] = value
            patterns.append("".join(chars))
    return patterns


def summarize_endpoint_patterns(args: argparse.Namespace, width: float) -> None:
    target = z4(width, args.z4_samples)
    print(
        f"w={width:.12g}  Z4={target:.12g}  "
        f"endpoint-count={args.endpoint_count}"
    )
    for pattern_text in endpoint_patterns_with_count(args.endpoint_count):
        pattern = parse_endpoint_pattern(pattern_text)
        branch_choices = branch_choices_for_args(args)
        vertex_choices = vertex_choices_for_args(args)
        best = CaseMinimum(math.inf, ("LA", "LA", "LA"), (0, 0, 0, 0), (0.0,) * 4)
        for branches in branch_choices:
            for vertex in vertex_choices:
                if args.lower_residual and not in_lower_residual_case(branches, vertex):
                    continue
                candidate = minimize_endpoint_pattern(width, branches, vertex, pattern)
                if candidate.value < best.value:
                    best = candidate
        angles = " ".join(f"{angle:.6f}" for angle in best.angles)
        print(
            f"  pattern={pattern_text}  value={best.value:.12g}  "
            f"gap={best.value - target:+.3e}  branches={''.join(best.branches)}  "
            f"vertex={''.join(map(str, best.vertex))}  angles={angles}"
        )


def minimize_principal_endpoint_reduction(
    width: float, grid_count: int, sweeps: int
) -> PrincipalEndpointReductionMinimum:
    b_theta = golden_min(lambda theta: branch_b(width, theta), EPS, math.pi / 2.0 - EPS)[1]
    seeds = [
        EPS,
        math.pi / 12.0,
        math.pi / 8.0,
        math.pi / 6.0,
        math.pi / 5.0,
        math.pi / 4.0,
        3.0 * math.pi / 10.0,
        math.pi / 3.0,
        5.0 * math.pi / 12.0,
        math.pi / 2.0 - EPS,
        b_theta,
    ]
    for index in range(grid_count + 1):
        seeds.append(EPS + (math.pi / 2.0 - 2.0 * EPS) * index / grid_count)
    seeds = sorted(set(round(seed, 15) for seed in seeds))

    best = PrincipalEndpointReductionMinimum(
        math.inf,
        math.pi / 4.0,
        math.pi / 4.0,
        EndpointMinimum(math.inf, math.pi / 4.0, ""),
        EndpointMinimum(math.inf, math.pi / 4.0, ""),
    )
    for beta_start in seeds:
        for gamma_start in seeds:
            beta = float(beta_start)
            gamma = float(gamma_start)
            current = principal_endpoint_reduction_value(width, beta, gamma)
            for _ in range(sweeps):
                changed = False

                beta_value, beta_candidate = golden_min(
                    lambda angle: principal_endpoint_reduction_value(
                        width, angle, gamma
                    ).value,
                    EPS,
                    math.pi / 2.0 - EPS,
                )
                if beta_value + 1.0e-10 < current.value:
                    beta = beta_candidate
                    current = principal_endpoint_reduction_value(width, beta, gamma)
                    changed = True

                gamma_value, gamma_candidate = golden_min(
                    lambda angle: principal_endpoint_reduction_value(
                        width, beta, angle
                    ).value,
                    EPS,
                    math.pi / 2.0 - EPS,
                )
                if gamma_value + 1.0e-10 < current.value:
                    gamma = gamma_candidate
                    current = principal_endpoint_reduction_value(width, beta, gamma)
                    changed = True

                if not changed:
                    break
            if current.value < best.value:
                best = current
    return best


def analyze_principal_endpoint_reduction(args: argparse.Namespace, width: float) -> None:
    target = z4(width, args.z4_samples)
    best = minimize_principal_endpoint_reduction(
        width, args.endpoint_grid, args.sweeps
    )
    common_theta = golden_min(
        lambda theta: branch_b(width, theta),
        EPS,
        math.pi / 2.0 - EPS,
    )[1]
    branch_theta = principal_endpoint_reduction_value(width, common_theta, common_theta)
    print(f"w={width:.12g}  Z4={target:.12g}  principal-endpoint-reduction")
    for label, result in (("best", best), ("branch-theta", branch_theta)):
        print(
            f"  {label}: value={result.value:.12g}  gap={result.value - target:+.3e}  "
            f"beta={result.beta:.6f}  gamma={result.gamma:.6f}  "
            f"left=({result.left.source}, alpha={result.left.alpha:.6f}, "
            f"value={result.left.value:.12g})  "
            f"right=({result.right.source}, alpha={result.right.alpha:.6f}, "
            f"value={result.right.value:.12g})"
        )


PRINCIPAL_ENDPOINT_SOURCES = ("same", "pi_over_2", "stationary_le", "stationary_ge")


def minimize_principal_candidate_pair(
    width: float,
    left_source: str,
    right_source: str,
    grid_count: int,
    sweeps: int,
) -> PrincipalEndpointReductionMinimum:
    b_theta = golden_min(lambda theta: branch_b(width, theta), EPS, math.pi / 2.0 - EPS)[1]
    seeds = [
        EPS,
        math.pi / 12.0,
        math.pi / 8.0,
        math.pi / 6.0,
        math.pi / 5.0,
        math.pi / 4.0,
        3.0 * math.pi / 10.0,
        math.pi / 3.0,
        5.0 * math.pi / 12.0,
        math.pi / 2.0 - EPS,
        b_theta,
    ]
    for index in range(grid_count + 1):
        seeds.append(EPS + (math.pi / 2.0 - 2.0 * EPS) * index / grid_count)
    seeds = sorted(set(round(seed, 15) for seed in seeds))

    best = PrincipalEndpointReductionMinimum(
        math.inf,
        math.pi / 4.0,
        math.pi / 4.0,
        EndpointMinimum(math.inf, math.nan, left_source),
        EndpointMinimum(math.inf, math.nan, right_source),
    )
    for beta_start in seeds:
        for gamma_start in seeds:
            beta = float(beta_start)
            gamma = float(gamma_start)
            current = principal_candidate_pair_value(
                width, beta, gamma, left_source, right_source
            )
            if math.isinf(current.value):
                continue
            for _ in range(sweeps):
                changed = False

                beta_value, beta_candidate = golden_min(
                    lambda angle: principal_candidate_pair_value(
                        width, angle, gamma, left_source, right_source
                    ).value,
                    EPS,
                    math.pi / 2.0 - EPS,
                )
                if beta_value + 1.0e-10 < current.value:
                    beta = beta_candidate
                    current = principal_candidate_pair_value(
                        width, beta, gamma, left_source, right_source
                    )
                    changed = True

                gamma_value, gamma_candidate = golden_min(
                    lambda angle: principal_candidate_pair_value(
                        width, beta, angle, left_source, right_source
                    ).value,
                    EPS,
                    math.pi / 2.0 - EPS,
                )
                if gamma_value + 1.0e-10 < current.value:
                    gamma = gamma_candidate
                    current = principal_candidate_pair_value(
                        width, beta, gamma, left_source, right_source
                    )
                    changed = True

                if not changed:
                    break
            if current.value < best.value:
                best = current
    return best


def analyze_principal_candidate_pairs(args: argparse.Namespace, width: float) -> None:
    target = z4(width, args.z4_samples)
    source_pairs = list(itertools.product(PRINCIPAL_ENDPOINT_SOURCES, repeat=2))
    if args.source_pair:
        left_source, right_source = parse_source_pair(args.source_pair)
        source_pairs = [(left_source, right_source)]
    rows = []
    for left_source, right_source in source_pairs:
        result = minimize_principal_candidate_pair(
            width,
            left_source,
            right_source,
            args.endpoint_grid,
            args.sweeps,
        )
        rows.append((result.value - target, left_source, right_source, result))
    rows.sort(key=lambda row: row[0])
    print(f"w={width:.12g}  Z4={target:.12g}  principal-candidate-pairs")
    for gap, left_source, right_source, result in rows[: args.top]:
        if math.isinf(result.value):
            print(f"  {left_source}/{right_source}: infeasible")
            continue
        print(
            f"  {left_source}/{right_source}: value={result.value:.12g}  "
            f"gap={gap:+.3e}  beta={result.beta:.6f}  gamma={result.gamma:.6f}  "
            f"left_alpha={result.left.alpha:.6f}  right_alpha={result.right.alpha:.6f}"
        )


def analyze_same_surface_critical_points(args: argparse.Namespace, width: float) -> None:
    try:
        from scipy.optimize import root
    except ImportError as exc:
        raise SystemExit("scipy is required for --same-surface-critical") from exc

    target = z4(width, args.z4_samples)
    roots: list[tuple[float, float, float, float, float]] = []

    def add_root(beta: float, gamma: float) -> None:
        if not (EPS < beta < math.pi / 2.0 - EPS and EPS < gamma < math.pi / 2.0 - EPS):
            return
        grad = same_surface_piece_gradient(width, beta, gamma)
        if grad is None:
            return
        grad_norm = math.hypot(*grad)
        if grad_norm > 1.0e-5:
            return
        for old_beta, old_gamma, *_ in roots:
            if abs(beta - old_beta) < 1.0e-5 and abs(gamma - old_gamma) < 1.0e-5:
                return
        value = same_surface_value(width, beta, gamma)
        roots.append((beta, gamma, value, value - target, grad_norm))

    grid = [
        EPS + (math.pi / 2.0 - 2.0 * EPS) * index / args.critical_grid
        for index in range(1, args.critical_grid)
    ]
    b_theta = golden_min(lambda theta: branch_b(width, theta), EPS, math.pi / 2.0 - EPS)[1]
    seeds = sorted(set([*grid, b_theta]))
    def root_residual(pair: tuple[float, float]) -> tuple[float, float]:
        beta, gamma = pair
        if not (EPS < beta < math.pi / 2.0 - EPS and EPS < gamma < math.pi / 2.0 - EPS):
            return (1.0e6 + beta, 1.0e6 + gamma)
        gradient = same_surface_piece_gradient(width, beta, gamma)
        if gradient is None:
            return (1.0e6 + beta - gamma, 1.0e6 + gamma - beta)
        return gradient

    for beta_start in seeds:
        for gamma_start in seeds:
            result = root(
                root_residual,
                (beta_start, gamma_start),
                method="hybr",
            )
            if result.success:
                add_root(float(result.x[0]), float(result.x[1]))

    roots.sort(key=lambda row: row[2])
    diagonal = principal_candidate_pair_value(width, b_theta, b_theta, "same", "same")
    print(f"w={width:.12g}  Z4={target:.12g}  same-surface-critical")
    print(
        f"  diagonal: value={diagonal.value:.12g}  "
        f"gap={diagonal.value - target:+.3e}  theta={b_theta:.9f}"
    )
    if not roots:
        print("  no off-diagonal smooth critical points found")
        return
    for beta, gamma, value, gap, grad_norm in roots[: args.top]:
        print(
            f"  offdiag: value={value:.12g}  gap={gap:+.3e}  "
            f"beta={beta:.9f}  gamma={gamma:.9f}  "
            f"delta={gamma - beta:+.3e}  grad={grad_norm:.3e}"
        )


def stationary_ge_same_value(width: float, beta: float, gamma: float) -> float:
    return principal_candidate_pair_value(width, beta, gamma, "stationary_ge", "same").value


def stationary_ge_same_piece_gradient(
    width: float, beta: float, gamma: float
) -> tuple[float, float] | None:
    if abs(beta - gamma) <= 1.0e-7:
        return None
    sin_beta = math.sin(beta)
    cos_beta = math.cos(beta)
    sin_gamma = math.sin(gamma)
    cos_gamma = math.cos(gamma)
    if min(sin_beta, cos_beta, sin_gamma) <= EPS:
        return None

    stationary_cos = 2.0 * width - cos_beta + sin_beta
    if not (0.0 < stationary_cos < cos_beta):
        return None
    stationary_sin = math.sqrt(max(0.0, 1.0 - stationary_cos * stationary_cos))

    distance = abs(gamma - beta)
    rho_value = 0.5 * (1.0 + math.cos(distance) + math.sin(distance))
    rho_prime = 0.5 * (math.cos(distance) - math.sin(distance))
    sign = 1.0 if gamma > beta else -1.0
    rho_beta = -sign * rho_prime
    rho_gamma = sign * rho_prime

    endpoint_beta = (
        cos_beta
        - sin_beta
        - stationary_cos * (sin_beta + cos_beta) / stationary_sin
    ) / 2.0
    middle_beta = (
        rho_beta / cos_beta
        + rho_value * sin_beta / (cos_beta * cos_beta)
        - width / (cos_beta * cos_beta)
    )
    same_gamma = rho_gamma / cos_beta + (
        width - cos_gamma
    ) / (sin_gamma * sin_gamma)
    return endpoint_beta + middle_beta, same_gamma


def analyze_stationary_ge_same_critical_points(
    args: argparse.Namespace, width: float
) -> None:
    try:
        from scipy.optimize import root
    except ImportError as exc:
        raise SystemExit("scipy is required for --stationary-ge-same-critical") from exc

    target = z4(width, args.z4_samples)
    roots: list[tuple[float, float, float, float, float]] = []

    def add_root(beta: float, gamma: float) -> None:
        if not (EPS < beta < math.pi / 2.0 - EPS and EPS < gamma < math.pi / 2.0 - EPS):
            return
        gradient = stationary_ge_same_piece_gradient(width, beta, gamma)
        if gradient is None:
            return
        grad_norm = math.hypot(*gradient)
        if grad_norm > 1.0e-5:
            return
        for old_beta, old_gamma, *_ in roots:
            if abs(beta - old_beta) < 1.0e-5 and abs(gamma - old_gamma) < 1.0e-5:
                return
        value = stationary_ge_same_value(width, beta, gamma)
        roots.append((beta, gamma, value, value - target, grad_norm))

    def root_residual(pair: tuple[float, float]) -> tuple[float, float]:
        beta, gamma = pair
        if not (EPS < beta < math.pi / 2.0 - EPS and EPS < gamma < math.pi / 2.0 - EPS):
            return (1.0e6 + beta, 1.0e6 + gamma)
        gradient = stationary_ge_same_piece_gradient(width, beta, gamma)
        if gradient is None:
            return (1.0e6 + beta - gamma, 1.0e6 + gamma - beta)
        return gradient

    grid = [
        EPS + (math.pi / 2.0 - 2.0 * EPS) * index / args.critical_grid
        for index in range(1, args.critical_grid)
    ]
    seeds = sorted(set(grid))
    for beta_start in seeds:
        for gamma_start in seeds:
            result = root(root_residual, (beta_start, gamma_start), method="hybr")
            if result.success:
                add_root(float(result.x[0]), float(result.x[1]))

    roots.sort(key=lambda row: row[2])
    print(f"w={width:.12g}  Z4={target:.12g}  stationary-ge/same-critical")
    if not roots:
        print("  no off-diagonal smooth critical points found")
        return
    for beta, gamma, value, gap, grad_norm in roots[: args.top]:
        left = principal_endpoint_candidate_by_source(width, beta, "stationary_ge")
        assert left is not None
        print(
            f"  offdiag: value={value:.12g}  gap={gap:+.3e}  "
            f"beta={beta:.9f}  gamma={gamma:.9f}  "
            f"alpha={left.alpha:.9f}  delta={gamma - beta:+.3e}  "
            f"grad={grad_norm:.3e}"
        )


def analyze_same_surface_eliminated(args: argparse.Namespace) -> None:
    rows = {"gamma_gt_beta": [], "beta_gt_gamma": []}
    for beta_index in range(1, args.critical_grid):
        beta = EPS + (math.pi / 2.0 - 2.0 * EPS) * beta_index / args.critical_grid
        for gamma_index in range(1, args.critical_grid):
            gamma = EPS + (math.pi / 2.0 - 2.0 * EPS) * gamma_index / args.critical_grid
            if abs(beta - gamma) <= 1.0e-8:
                continue
            result = same_surface_eliminated_residual(beta, gamma)
            if result is None:
                continue
            width, residual = result
            if not (0.0 <= width <= INV_SQRT2):
                continue
            key = "gamma_gt_beta" if gamma > beta else "beta_gt_gamma"
            value = same_surface_value(width, beta, gamma)
            rows[key].append((residual, width, beta, gamma, value))

    print(
        f"same-surface-eliminated  grid={args.critical_grid}  "
        f"transition-w=0..{INV_SQRT2:.12g}"
    )
    for key, values in rows.items():
        if not values:
            print(f"  {key}: no grid points with induced transition width")
            continue
        min_row = min(values, key=lambda row: row[0])
        max_row = max(values, key=lambda row: row[0])
        closest = min(values, key=lambda row: abs(row[0]))
        print(
            f"  {key}: count={len(values)}  "
            f"residual=[{min_row[0]:+.6g}, {max_row[0]:+.6g}]"
        )
        for label, row in (("min", min_row), ("max", max_row), ("closest", closest)):
            residual, width, beta, gamma, value = row
            print(
                f"    {label}: residual={residual:+.6g}  w={width:.9f}  "
                f"beta={beta:.6f}  gamma={gamma:.6f}  "
                f"value={value:.9f}"
            )


def analyze_same_surface_eliminated_roots(args: argparse.Namespace) -> None:
    roots: list[tuple[float, float, float, float]] = []

    def residual_at(beta: float, gamma: float) -> float | None:
        result = same_surface_eliminated_residual(beta, gamma)
        if result is None:
            return None
        width, residual = result
        if not (0.0 <= width <= INV_SQRT2):
            return None
        return residual

    def add_root(beta: float, gamma: float) -> None:
        result = same_surface_eliminated_residual(beta, gamma)
        if result is None:
            return
        width, residual = result
        if abs(residual) > 1.0e-6 or not (0.0 <= width <= INV_SQRT2):
            return
        for old_width, old_beta, old_gamma, _ in roots:
            if (
                abs(width - old_width) < 1.0e-5
                and abs(beta - old_beta) < 1.0e-5
                and abs(gamma - old_gamma) < 1.0e-5
            ):
                return
        roots.append((width, beta, gamma, same_surface_value(width, beta, gamma)))

    grid = [
        EPS + (math.pi / 2.0 - 2.0 * EPS) * index / args.critical_grid
        for index in range(1, args.critical_grid)
    ]
    for beta in grid:
        previous_gamma = None
        previous_residual = None
        for gamma in grid:
            if abs(beta - gamma) <= 1.0e-8:
                previous_gamma = None
                previous_residual = None
                continue
            residual = residual_at(beta, gamma)
            if residual is None:
                previous_gamma = None
                previous_residual = None
                continue
            if previous_residual is not None and residual * previous_residual <= 0.0:
                lo = previous_gamma
                hi = gamma
                flo = previous_residual
                fhi = residual
                for _ in range(80):
                    mid = 0.5 * (lo + hi)
                    fmid = residual_at(beta, mid)
                    if fmid is None:
                        break
                    if abs(fmid) < 1.0e-10:
                        lo = hi = mid
                        break
                    if flo * fmid <= 0.0:
                        hi = mid
                        fhi = fmid
                    else:
                        lo = mid
                        flo = fmid
                add_root(beta, 0.5 * (lo + hi))
            previous_gamma = gamma
            previous_residual = residual

    roots.sort(key=lambda row: row[3])
    transition_roots = [root for root in roots if root[0] > TAU]
    print(
        f"same-surface-eliminated-roots  grid={args.critical_grid}  "
        f"transition-w=0..{INV_SQRT2:.12g}"
    )
    if not roots:
        print("  no eliminated roots found")
        return
    gaps = [(value - z4(width, args.z4_samples), width, beta, gamma, value) for width, beta, gamma, value in roots]
    min_value = min(roots, key=lambda row: row[3])
    max_width = max(roots, key=lambda row: row[0])
    min_gap = min(gaps, key=lambda row: row[0])
    print(
        f"  summary: roots={len(roots)}  "
        f"min_value={min_value[3]:.12g} at w={min_value[0]:.9f}  "
        f"max_w={max_width[0]:.9f} value={max_width[3]:.12g}  "
        f"min_gap={min_gap[0]:+.3e} at w={min_gap[1]:.9f}  "
        f"transition_roots={len(transition_roots)}"
    )
    if transition_roots:
        first_transition = min(transition_roots, key=lambda row: row[3])
        print(
            f"  transition-min: value={first_transition[3]:.12g}  "
            f"w={first_transition[0]:.9f}  beta={first_transition[1]:.6f}  "
            f"gamma={first_transition[2]:.6f}"
        )
    for width, beta, gamma, value in roots[: args.top]:
        target = z4(width, args.z4_samples)
        print(
            f"  value={value:.12g}  gap={value - target:+.3e}  "
            f"w={width:.9f}  beta={beta:.6f}  gamma={gamma:.6f}  "
            f"delta={gamma - beta:+.6f}"
        )


def gamma_gt_beta_eliminated_terms(
    tangent_beta: float, angle_gap: float
) -> tuple[float, float, float, float]:
    """Return (width, residual, residual_minus_endpoint, envelope_cubic)."""
    t = tangent_beta
    q = angle_gap
    cosine = math.cos(q)
    sine = math.sin(q)
    p_value = 0.5 * (cosine - sine)
    r_value = 0.5 * (1.0 + cosine + sine)
    numerator = cosine - t * sine - p_value * (t * cosine + sine) ** 2
    width = numerator / math.sqrt(1.0 + t * t)
    residual = (1.0 - t * t) * numerator - 1.0 - p_value * t * t + r_value * t**3
    endpoint_residual = cosine - p_value * sine * sine - 1.0
    endpoint_gap = residual - endpoint_residual
    return width, residual, endpoint_gap, endpoint_gap / t


def analyze_gamma_gt_beta_transition_sign(args: argparse.Namespace) -> None:
    transition_rows = []
    violations = []
    for q_index in range(1, args.critical_grid):
        q = EPS + (math.pi / 2.0 - 2.0 * EPS) * q_index / args.critical_grid
        upper_t = 1.0 / math.tan(q)
        if upper_t <= EPS:
            continue
        for t_index in range(args.critical_grid + 1):
            t = EPS + (upper_t - 2.0 * EPS) * t_index / args.critical_grid
            width, residual, endpoint_gap, envelope_cubic = (
                gamma_gt_beta_eliminated_terms(t, q)
            )
            if width <= TAU:
                continue
            row = (width, residual, endpoint_gap, envelope_cubic, t, q)
            transition_rows.append(row)
            if residual >= 0.0 or t >= 1.2:
                violations.append(row)

    print(
        f"gamma-gt-beta-transition-sign  grid={args.critical_grid}  "
        f"tau={TAU:.12g}"
    )
    if not transition_rows:
        print("  no sampled rows with induced width above tau")
        return

    max_transition_residual = max(transition_rows, key=lambda row: row[1])
    max_t = max(transition_rows, key=lambda row: row[4])
    max_endpoint_gap = max(transition_rows, key=lambda row: row[2])
    max_envelope_cubic = max(transition_rows, key=lambda row: row[3])
    print(
        f"  transition_rows={len(transition_rows)}  "
        f"violations={len(violations)}"
    )
    width, residual, endpoint_gap, envelope_cubic, t, q = max_transition_residual
    print(
        f"  max_residual={residual:+.6g}  w={width:.9f}  "
        f"t={t:.9f}  q={q:.9f}  F-F0={endpoint_gap:+.6g}  "
        f"P={envelope_cubic:+.6g}"
    )
    width, residual, endpoint_gap, envelope_cubic, t, q = max_t
    print(
        f"  max_t={t:.9f}  w={width:.9f}  "
        f"q={q:.9f}  residual={residual:+.6g}"
    )
    width, residual, endpoint_gap, envelope_cubic, t, q = max_endpoint_gap
    print(
        f"  max_F_minus_F0={endpoint_gap:+.6g}  w={width:.9f}  "
        f"t={t:.9f}  q={q:.9f}  residual={residual:+.6g}  "
        f"P={envelope_cubic:+.6g}"
    )
    width, residual, endpoint_gap, envelope_cubic, t, q = max_envelope_cubic
    print(
        f"  max_P={envelope_cubic:+.6g}  w={width:.9f}  "
        f"t={t:.9f}  q={q:.9f}  F-F0={endpoint_gap:+.6g}  "
        f"residual={residual:+.6g}"
    )
    if violations:
        width, residual, endpoint_gap, envelope_cubic, t, q = violations[0]
        print(
            f"  first_violation: w={width:.9f}  residual={residual:+.6g}  "
            f"t={t:.9f}  q={q:.9f}  F-F0={endpoint_gap:+.6g}  "
            f"P={envelope_cubic:+.6g}"
        )


def analyze_gamma_gt_beta_envelope_roots(args: argparse.Namespace) -> None:
    """Scan where the envelope cubic can become positive."""
    positive_rows = []
    positive_width_rows = []
    bounded_t_positive_width_rows = []
    root_rows = []
    for q_index in range(1, args.critical_grid):
        q = EPS + (math.pi / 2.0 - 2.0 * EPS) * q_index / args.critical_grid
        upper_t = 1.0 / math.tan(q)
        if upper_t <= EPS:
            continue

        previous_t = EPS
        *_, previous_p = gamma_gt_beta_eliminated_terms(previous_t, q)
        for t_index in range(1, args.critical_grid + 1):
            t = EPS + (upper_t - 2.0 * EPS) * t_index / args.critical_grid
            width, _, _, envelope_cubic = gamma_gt_beta_eliminated_terms(t, q)
            if envelope_cubic > 0.0:
                positive_rows.append((width, envelope_cubic, t, q))
                if width > 0.0:
                    positive_width_rows.append((width, envelope_cubic, t, q))
                    if t <= 1.2:
                        bounded_t_positive_width_rows.append((width, envelope_cubic, t, q))

            if previous_p < 0.0 <= envelope_cubic:
                lo = previous_t
                hi = t
                for _ in range(80):
                    mid = 0.5 * (lo + hi)
                    *_, mid_p = gamma_gt_beta_eliminated_terms(mid, q)
                    if mid_p >= 0.0:
                        hi = mid
                    else:
                        lo = mid
                root_t = 0.5 * (lo + hi)
                root_width, _, _, root_p = gamma_gt_beta_eliminated_terms(root_t, q)
                root_rows.append((root_width, root_p, root_t, q))

            previous_t = t
            previous_p = envelope_cubic

    print(
        f"gamma-gt-beta-envelope-roots  grid={args.critical_grid}  "
        f"tau={TAU:.12g}"
    )
    if positive_rows:
        width, envelope_cubic, t, q = max(positive_rows, key=lambda row: row[0])
        print(
            f"  positive_rows={len(positive_rows)}  "
            f"max_width_with_P_positive={width:.9f}  "
            f"P={envelope_cubic:+.6g}  t={t:.9f}  q={q:.9f}"
        )
    else:
        print("  positive_rows=0")

    if positive_width_rows:
        width, envelope_cubic, t, q = max(positive_width_rows, key=lambda row: row[0])
        print(
            f"  positive_width_rows={len(positive_width_rows)}  "
            f"max_positive_width_with_P_positive={width:.9f}  "
            f"P={envelope_cubic:+.6g}  t={t:.9f}  q={q:.9f}"
        )
    else:
        print("  positive_width_rows=0")

    if bounded_t_positive_width_rows:
        width, envelope_cubic, t, q = max(
            bounded_t_positive_width_rows, key=lambda row: row[0]
        )
        print(
            f"  bounded_t_positive_width_rows={len(bounded_t_positive_width_rows)}  "
            f"max_bounded_t_positive_width={width:.9f}  "
            f"P={envelope_cubic:+.6g}  t={t:.9f}  q={q:.9f}"
        )
    else:
        print("  bounded_t_positive_width_rows=0")

    if root_rows:
        width, envelope_cubic, t, q = max(root_rows, key=lambda row: row[0])
        print(
            f"  roots={len(root_rows)}  max_root_width={width:.9f}  "
            f"P={envelope_cubic:+.6g}  t={t:.9f}  q={q:.9f}"
        )
        limit_t = math.sqrt(5.0) - 1.0
        limit_width = (math.sqrt(5.0) - 2.0) / math.sqrt(7.0 - 2.0 * math.sqrt(5.0))
        print(
            f"  q_to_0_limit: t={limit_t:.9f}  "
            f"width={limit_width:.9f}  width-tau={limit_width - TAU:+.6g}"
        )
    else:
        print("  roots=0")


def gamma_gt_beta_tangent_terms(tangent_beta: float, tangent_gap: float) -> tuple[float, float, float, float]:
    """Return (width, target_value, K, M) in the x=tan(q) coordinates."""
    t = tangent_beta
    x = tangent_gap
    d_value = 1.0 + x * x
    radical = d_value**1.5
    k_value = 2.0 * d_value * (1.0 - t * x) - (1.0 - x) * (t + x) ** 2
    m_value = (
        (1.0 - x) * t**3
        + (1.0 + 5.0 * x - x * x + 3.0 * x**3) * t * t
        - 2.0 * (x + t) * (x * x - x + 2.0)
    )
    width = k_value / (2.0 * radical * math.sqrt(1.0 + t * t))
    target_value = m_value + radical * t * t
    return width, target_value, k_value, m_value


def analyze_gamma_gt_beta_tangent_target(args: argparse.Namespace) -> None:
    """Scan the tangent-coordinate target from the TeX reduction."""
    transition_rows = []
    violations = []
    identity_errors = []
    polynomial_rows = []
    slab_polynomial_rows = []
    for q_index in range(1, args.critical_grid):
        q = EPS + (math.pi / 2.0 - 2.0 * EPS) * q_index / args.critical_grid
        x = math.tan(q)
        upper_t = min(1.0 / x, 1.2)
        if upper_t <= EPS:
            continue
        for t_index in range(1, args.critical_grid + 1):
            t = EPS + (upper_t - 2.0 * EPS) * t_index / args.critical_grid
            width, target_value, k_value, m_value = gamma_gt_beta_tangent_terms(t, x)
            trig_width, _, _, envelope_cubic = gamma_gt_beta_eliminated_terms(t, q)
            identity_errors.append(
                (
                    abs(width - trig_width),
                    abs(target_value / (2.0 * (1.0 + x * x) ** 1.5) - envelope_cubic),
                    t,
                    q,
                )
            )
            polynomial_margin = (
                4.0 * (1.0 + t * t) * m_value * m_value
                - 25.0 * k_value * k_value * t**4
            )
            if k_value > 0.0:
                slab_polynomial_rows.append(
                    (polynomial_margin, width, t, q, x, k_value, m_value)
                )
            if width <= TAU:
                continue
            polynomial_rows.append((polynomial_margin, width, t, q, x, k_value, m_value))
            row = (target_value, width, t, q, x, k_value, m_value)
            transition_rows.append(row)
            if target_value > 0.0:
                violations.append(row)

    print(
        f"gamma-gt-beta-tangent-target  grid={args.critical_grid}  "
        f"tau={TAU:.12g}"
    )
    if identity_errors:
        width_error, p_error, t, q = max(identity_errors, key=lambda row: max(row[0], row[1]))
        print(
            f"  max_identity_error: width={width_error:.3e}  "
            f"P={p_error:.3e}  t={t:.9f}  q={q:.9f}"
        )
    if not transition_rows:
        print("  no sampled rows with induced width above tau")
        return

    if slab_polynomial_rows:
        polynomial_margin, width, t, q, x, k_value, m_value = min(
            slab_polynomial_rows, key=lambda row: row[0]
        )
        print(
            f"  slab_K_positive_rows={len(slab_polynomial_rows)}  "
            f"min_slab_polynomial_margin={polynomial_margin:+.6g}  "
            f"w={width:.9f}  t={t:.9f}  q={q:.9f}  x={x:.9f}"
        )

    target_value, width, t, q, x, k_value, m_value = max(
        transition_rows, key=lambda row: row[0]
    )
    print(
        f"  transition_rows={len(transition_rows)}  violations={len(violations)}"
    )
    print(
        f"  max_target={target_value:+.6g}  w={width:.9f}  "
        f"t={t:.9f}  q={q:.9f}  x={x:.9f}  K={k_value:.9f}  M={m_value:+.6g}"
    )
    polynomial_margin, width, t, q, x, k_value, m_value = min(
        polynomial_rows, key=lambda row: row[0]
    )
    print(
        f"  min_polynomial_margin={polynomial_margin:+.6g}  w={width:.9f}  "
        f"t={t:.9f}  q={q:.9f}  x={x:.9f}"
    )
    if violations:
        target_value, width, t, q, x, k_value, m_value = violations[0]
        print(
            f"  first_violation: target={target_value:+.6g}  w={width:.9f}  "
            f"t={t:.9f}  q={q:.9f}  x={x:.9f}"
        )


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--width",
        type=float,
        action="append",
        help="width to inspect; may be supplied more than once",
    )
    parser.add_argument("--top", type=int, default=12)
    parser.add_argument(
        "--branches",
        help="single branch word, e.g. LALARALP; omit only for an exhaustive scan",
    )
    parser.add_argument(
        "--vertex",
        help="single side vertex, e.g. 0101; omit only for an exhaustive scan",
    )
    parser.add_argument(
        "--residual-vertices",
        action="store_true",
        help=(
            "omit constant side vertices 0000 and 1111, which are already "
            "covered by the constant-side lower bound"
        ),
    )
    parser.add_argument(
        "--lower-residual",
        action="store_true",
        help=(
            "restrict branch/vertex cases to the lower-transition residual "
            "left after the correct-axis branch reduction"
        ),
    )
    parser.add_argument("--random-starts", type=int, default=0)
    parser.add_argument("--sweeps", type=int, default=2)
    parser.add_argument("--z4-samples", type=int, default=1000)
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument(
        "--common-angle",
        action="store_true",
        help="minimize each branch/vertex case only over the common-angle subspace",
    )
    parser.add_argument(
        "--common-angle-forms",
        action="store_true",
        help="print the distinct (k, alpha, beta) forms in the common-angle formula",
    )
    parser.add_argument(
        "--branch-crossover",
        action="store_true",
        help="print the scalar diagonal/alternating branch crossover",
    )
    parser.add_argument(
        "--classify-common-angle-forms",
        action="store_true",
        help="minimize the distinct common-angle forms for the selected widths",
    )
    parser.add_argument(
        "--compare-full-common",
        action="store_true",
        help="compare full four-angle minimization with common-angle minimization",
    )
    parser.add_argument(
        "--analyze-endpoint-pattern",
        action="store_true",
        help="optimize branch/vertex cases with selected angles fixed at endpoints",
    )
    parser.add_argument(
        "--endpoint-pattern",
        help="four chars for --analyze-endpoint-pattern: 0, 1, or x",
    )
    parser.add_argument(
        "--summarize-endpoint-patterns",
        action="store_true",
        help="summarize best cases over all endpoint patterns with a fixed count",
    )
    parser.add_argument(
        "--principal-endpoint-reduction",
        action="store_true",
        help=(
            "minimize the two-angle endpoint-reduced principal alternating "
            "branch from Lemma lem:principal-alternating-endpoint-reduction"
        ),
    )
    parser.add_argument(
        "--principal-candidate-pairs",
        action="store_true",
        help=(
            "minimize each finite endpoint-candidate source pair in the "
            "principal alternating endpoint reduction"
        ),
    )
    parser.add_argument(
        "--source-pair",
        help=(
            "restrict --principal-candidate-pairs to one pair, e.g. "
            "same/same or stationary_ge/same"
        ),
    )
    parser.add_argument(
        "--same-surface-critical",
        action="store_true",
        help="search for interior critical points of the same/same candidate surface",
    )
    parser.add_argument(
        "--stationary-ge-same-critical",
        action="store_true",
        help="search for interior critical points of the stationary_ge/same candidate surface",
    )
    parser.add_argument(
        "--same-surface-eliminated",
        action="store_true",
        help=(
            "scan the beta-equation residual after eliminating w from the "
            "gamma stationarity equation of the same/same surface"
        ),
    )
    parser.add_argument(
        "--same-surface-eliminated-roots",
        action="store_true",
        help="locate sign-change roots of the eliminated same/same stationarity residual",
    )
    parser.add_argument(
        "--gamma-gt-beta-transition-sign",
        action="store_true",
        help="scan the remaining gamma > beta transition sign criterion",
    )
    parser.add_argument(
        "--gamma-gt-beta-envelope-roots",
        action="store_true",
        help="scan roots of the gamma > beta envelope cubic P_-(t,q)",
    )
    parser.add_argument(
        "--gamma-gt-beta-tangent-target",
        action="store_true",
        help="scan the x=tan(q) target for the gamma > beta sign criterion",
    )
    parser.add_argument(
        "--endpoint-count",
        type=int,
        default=1,
        help="number of fixed endpoint angles for --summarize-endpoint-patterns",
    )
    parser.add_argument(
        "--endpoint-grid",
        type=int,
        default=10,
        help="grid seed count for --principal-endpoint-reduction",
    )
    parser.add_argument(
        "--critical-grid",
        type=int,
        default=8,
        help="interior grid seed count for --same-surface-critical",
    )
    parser.add_argument(
        "--sort-by",
        choices=("improvement", "full-gap", "common-gap"),
        default="improvement",
        help="sort order for --compare-full-common output",
    )
    return parser.parse_args()


def parse_branches(text: str) -> tuple[str, str, str]:
    if len(text) != 6:
        raise SystemExit("--branches must have length 6, e.g. LALARALP")
    branches = tuple(text[index : index + 2] for index in range(0, 6, 2))
    if any(branch not in BRANCHES for branch in branches):
        raise SystemExit(f"invalid --branches value: {text}")
    return branches


def parse_vertex(text: str) -> tuple[int, int, int, int]:
    if len(text) != 4 or any(char not in "01" for char in text):
        raise SystemExit("--vertex must be four binary digits, e.g. 0101")
    return tuple(int(char) for char in text)


def parse_source_pair(text: str) -> tuple[str, str]:
    parts = tuple(text.split("/"))
    if len(parts) != 2 or any(part not in PRINCIPAL_ENDPOINT_SOURCES for part in parts):
        choices = ", ".join(PRINCIPAL_ENDPOINT_SOURCES)
        raise SystemExit(
            f"--source-pair must be LEFT/RIGHT with sources from: {choices}"
        )
    return parts


def is_lower_correct_axis_case(
    branches: tuple[str, str, str], vertex: tuple[int, int, int, int]
) -> bool:
    if vertex == (0, 1, 0, 1):
        return (
            branches[0] in ("LA", "RA")
            and branches[1] in ("LP", "RP")
            and branches[2] in ("LA", "RA")
        )
    if vertex == (1, 0, 1, 0):
        return (
            branches[0] in ("LP", "RP")
            and branches[1] in ("LA", "RA")
            and branches[2] in ("LP", "RP")
        )
    return False


def in_lower_residual_case(
    branches: tuple[str, str, str], vertex: tuple[int, int, int, int]
) -> bool:
    return len(set(vertex)) > 1 and not is_lower_correct_axis_case(branches, vertex)


def branch_choices_for_args(args: argparse.Namespace) -> list[tuple[str, str, str]]:
    if args.branches:
        branches = [parse_branches(args.branches)]
    else:
        branches = list(itertools.product(BRANCHES, repeat=3))
    if args.lower_residual:
        vertices = vertex_choices_for_args(args, apply_lower_residual=False)
        branches = [
            branch
            for branch in branches
            if any(in_lower_residual_case(branch, vertex) for vertex in vertices)
        ]
    return branches


def vertex_choices_for_args(
    args: argparse.Namespace, apply_lower_residual: bool = True
) -> list[tuple[int, int, int, int]]:
    if args.vertex:
        vertices = [parse_vertex(args.vertex)]
    else:
        vertices = list(itertools.product((0, 1), repeat=4))
    if args.residual_vertices:
        vertices = [vertex for vertex in vertices if len(set(vertex)) > 1]
    if args.lower_residual and apply_lower_residual:
        branches = branch_choices_for_args(args)
        vertices = [
            vertex
            for vertex in vertices
            if any(in_lower_residual_case(branch, vertex) for branch in branches)
        ]
    return vertices


def main() -> None:
    args = parse_args()
    if args.branch_crossover:
        print_transition_branch_crossover()
        return
    if args.common_angle_forms:
        print_common_angle_forms()
        return
    widths = args.width
    if not widths:
        widths = [TAU + (INV_SQRT2 - TAU) * index / 4.0 for index in range(1, 4)]
    for width in widths:
        if not (0.0 < width < 1.0):
            raise SystemExit(f"width out of range: {width}")
        if args.classify_common_angle_forms:
            classify_common_angle_forms(args, width)
        elif args.compare_full_common:
            compare_full_and_common_angle(args, width)
        elif args.analyze_endpoint_pattern:
            analyze_endpoint_pattern(args, width)
        elif args.summarize_endpoint_patterns:
            summarize_endpoint_patterns(args, width)
        elif args.principal_endpoint_reduction:
            analyze_principal_endpoint_reduction(args, width)
        elif args.principal_candidate_pairs:
            analyze_principal_candidate_pairs(args, width)
        elif args.same_surface_critical:
            analyze_same_surface_critical_points(args, width)
        elif args.stationary_ge_same_critical:
            analyze_stationary_ge_same_critical_points(args, width)
        elif args.same_surface_eliminated:
            analyze_same_surface_eliminated(args)
            return
        elif args.same_surface_eliminated_roots:
            analyze_same_surface_eliminated_roots(args)
            return
        elif args.gamma_gt_beta_transition_sign:
            analyze_gamma_gt_beta_transition_sign(args)
            return
        elif args.gamma_gt_beta_envelope_roots:
            analyze_gamma_gt_beta_envelope_roots(args)
            return
        elif args.gamma_gt_beta_tangent_target:
            analyze_gamma_gt_beta_tangent_target(args)
            return
        elif args.common_angle:
            analyze_common_angle_width(args, width)
        else:
            analyze_width(args, width)


if __name__ == "__main__":
    main()
