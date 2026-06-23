"""Case-split driver for the center-area-lemma counter-example search.

The monolithic encoding in ``center_area_counterexample.py`` is logically
correct but its 8^3 = 512-way disjunction (each of the three pairs may be
separated by any of 4 edge-normal axes, on either of 2 sides) layered over the
degree-2 ``c_i^2 + s_i^2 = 1`` constraints is very hard for Z3's nlsat engine,
which returns ``unknown`` even after minutes.

nlsat is dramatically stronger on *conjunctive* polynomial systems, so here we
move the disjunctions up to the Python level: we enumerate every combination of
(separating axis, side) for the three pairs and hand Z3 a purely conjunctive
problem for each.  The original formula is unsat iff *every* one of the 512
sub-problems is unsat; if any sub-problem is sat, its model is a genuine
counter-example.

Run with no arguments to sweep all 512 cases in parallel.
"""

import itertools
import json
import os
import time
from multiprocessing import Pool

from z3 import And, Real, RealVal, Tactic, sat, unsat

TIMEOUT_MS = int(os.environ.get("CASE_TIMEOUT_MS", "30000"))
RESULTS_PATH = os.environ.get("CASE_RESULTS", "/tmp/casesplit_results.jsonl")


def dot(a, b):
    return a[0] * b[0] + a[1] * b[1]


def build_base():
    """Return (solver, V, axes_per_pair) with all non-disjunctive constraints."""
    s = Tactic("qfnra-nlsat").solver()
    s.set("timeout", TIMEOUT_MS)  # per-case timeout (ms)

    half = RealVal(1) / 2
    w, x, y = Real("w"), Real("x"), Real("y")
    c = [Real(f"c{i}") for i in range(3)]
    sn = [Real(f"s{i}") for i in range(3)]
    for i in range(3):
        s.add(c[i] * c[i] + sn[i] * sn[i] == 1)
        s.add(c[i] >= 0)   # first-quadrant orientation (90-degree symmetry)
        s.add(sn[i] >= 0)

    u = [(c[i], sn[i]) for i in range(3)]
    v = [(-sn[i], c[i]) for i in range(3)]
    C = [(RealVal(0), RealVal(0)), (w, RealVal(0)), (x, y)]

    def vertices(k):
        cx, cy = C[k]
        ux, uy = u[k]
        vx, vy = v[k]
        return [
            (cx + half * (su * ux + sv * vx), cy + half * (su * uy + sv * vy))
            for su in (1, -1)
            for sv in (1, -1)
        ]

    V = [vertices(k) for k in range(3)]

    # Domain.
    s.add(w > 0)
    s.add(w >= 1)
    s.add(x >= 0)
    s.add(2 * x <= w)
    s.add(y >= 0)
    s.add(y * w < 1)
    # Non-obtuse triangle (angle at C); angles at A,B come from x>=0, x<=w/2.
    s.add(x * x + y * y >= w * x)
    # Pairwise centre distances >= 1 (redundant) and the derived bound w^2 < 2.
    s.add(x * x + y * y >= 1)
    s.add((x - w) * (x - w) + y * y >= 1)
    s.add(w * w < 2)

    # Candidate separating axes for each pair: the 4 edge normals.
    axes_per_pair = {
        (0, 1): [u[0], v[0], u[1], v[1]],
        (0, 2): [u[0], v[0], u[2], v[2]],
        (1, 2): [u[1], v[1], u[2], v[2]],
    }
    return s, V, axes_per_pair


def separation_literal(V, n, i, j, side):
    """One disjunct of the separating-axis condition (a conjunction)."""
    pi = [dot(n, p) for p in V[i]]
    pj = [dot(n, p) for p in V[j]]
    if side == 0:  # all of i at or below all of j along n
        return And([a <= b for a in pi for b in pj])
    else:          # all of j at or below all of i along n
        return And([b <= a for a in pi for b in pj])


PAIRS = [(0, 1), (0, 2), (1, 2)]


def check_case(choice):
    """choice = ((axis_idx01, side01), (axis_idx02, side02), (axis_idx12, side12))."""
    s, V, axes_per_pair = build_base()
    for pair, (axis_idx, side) in zip(PAIRS, choice):
        n = axes_per_pair[pair][axis_idx]
        s.add(separation_literal(V, n, pair[0], pair[1], side))
    t = time.time()
    r = s.check()
    elapsed = time.time() - t
    status = "sat" if r == sat else "unsat" if r == unsat else "unknown"
    model = str(s.model()) if r == sat else None
    return (status, choice, model, elapsed)


def all_choices():
    per_pair = [(ai, side) for ai in range(4) for side in range(2)]  # 8 each
    return list(itertools.product(per_pair, repeat=3))  # 512


def summarize(records):
    counts = {"sat": 0, "unsat": 0, "unknown": 0}
    for r in records:
        counts[r["status"]] += 1
    n = len(records)
    completed = [r for r in records if r["status"] in ("sat", "unsat")]
    timed_out = [r for r in records if r["status"] == "unknown"]

    print("\n=== SUMMARY ===", flush=True)
    print(f"total cases:    {n}", flush=True)
    print(f"counts:         {counts}", flush=True)
    frac = 100.0 * len(completed) / n if n else 0.0
    print(
        f"completed (<{TIMEOUT_MS // 1000}s): {len(completed)}/{n} ({frac:.1f}%)",
        flush=True,
    )

    if completed:
        ts = sorted(r["elapsed"] for r in completed)

        def pct(p):
            return ts[min(len(ts) - 1, int(p / 100.0 * len(ts)))]

        print("\nruntime distribution of COMPLETED cases (seconds):", flush=True)
        print(f"  min   {ts[0]:.3f}", flush=True)
        print(f"  p50   {pct(50):.3f}", flush=True)
        print(f"  p90   {pct(90):.3f}", flush=True)
        print(f"  p99   {pct(99):.3f}", flush=True)
        print(f"  max   {ts[-1]:.3f}", flush=True)
        # coarse histogram
        edges = [0.01, 0.1, 0.5, 1, 2, 5, 10, 20, 30]
        print("\n  histogram (upper edge -> count):", flush=True)
        prev = 0.0
        for e in edges:
            cnt = sum(1 for t in ts if prev < t <= e)
            bar = "#" * cnt
            print(f"   ({prev:5.2f},{e:5.2f}]  {cnt:4d} {bar}", flush=True)
            prev = e

    print(f"\ntimed out (unknown): {len(timed_out)}", flush=True)
    if any(r["status"] == "sat" for r in records):
        print("\n!!! SAT case(s) found -> genuine counter-example:", flush=True)
        for r in records:
            if r["status"] == "sat":
                print(" choice:", r["choice"], flush=True)
                print(" model:", r["model"], flush=True)


if __name__ == "__main__":
    choices = all_choices()
    print(
        f"sweeping {len(choices)} conjunctive sub-problems, "
        f"timeout {TIMEOUT_MS // 1000}s each...",
        flush=True,
    )
    records = []
    counts = {"sat": 0, "unsat": 0, "unknown": 0}
    with open(RESULTS_PATH, "w") as fout, Pool() as pool:
        for i, (status, choice, model, elapsed) in enumerate(
            pool.imap_unordered(check_case, choices), 1
        ):
            rec = {
                "choice": choice,
                "status": status,
                "elapsed": elapsed,
                "model": model,
            }
            records.append(rec)
            fout.write(json.dumps(rec) + "\n")
            fout.flush()
            counts[status] += 1
            if i % 16 == 0 or status == "sat":
                print(
                    f"  {i}/{len(choices)}  "
                    f"unsat={counts['unsat']} sat={counts['sat']} "
                    f"unknown={counts['unknown']}",
                    flush=True,
                )

    summarize(records)
