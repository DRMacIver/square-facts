# Weighted unavoidable sets near side 4.6 (2026-06-10)

Goal investigated: prove `S_max(4.60, 4.60) <= 17` (current atlas upper is 18,
from `contained_equal_spaced_chord:4`), and ideally `<= 16`, which would give
`s(17) > 4.6`.

## Infrastructure added (committed)

- Weighted unavoidable sets: definition and dilation lemma in
  `doc/chapters/literature_review.tex`
  (`lem:weighted-rectangular-unavoidable`): if every unit square contained in
  `[0,A] x [0,B]` holds total point weight `>= 1`, then
  `S_max(a,b) <= floor(total weight)` for all `a < A`, `b < B`.
- `certify-weighted-unavoidable` (Rust, interval branch-and-bound, exact
  integer weight numerators).  Smoke-tested; atlas reader accepts
  `weighted_unavoidable_set_v1` in `s_witnesses/unavoidable/` (tests in
  `tests/test_unavoidable_cert_readers.py`).
- Search tooling in `scripts/`: `optimize_unavoidable.py` (adversarial
  subgradient), `polish_unavoidable.py` (proximal smoothed minimax),
  `fractional_packing_lp.py` (sampled primal LP), `weighted_unavoidable_lp.py`
  (cutting-plane LP over a candidate point grid, with cut-pool persistence).

## Empirical findings

All numbers are float estimates, not certified.

- Unweighted 17-point unavoidable sets: minimax coverage gap at side 4.61 is
  `~= +0.023` from every starting topology tried (4x4-rows-plus-center is
  forced by the theta=0 covering constraint).  Polish runs give gap
  `+0.0043` at side 4.52 and `+0.0107` at 4.56, so the 17-point threshold is
  `~= 4.49` -- just below 4.50, where the chord bound already yields 17.
  Unweighted 17-point sets therefore cannot improve any atlas cell.
- Unweighted 18-point sets exist at 4.61 (gap `-0.0005`, too thin to
  certify); also atlas-useless (chord already gives 18 at 4.60).
- The binding quantity for the whole method family is the fractional
  packing/piercing LP value `tau*(s)`.  A sampled primal at 4.61
  (square step 0.10, 24 angles, point step 0.07) gave `~= 17.22`, but that
  is biased low: the cutting-plane LP at 4.605 (candidate grid 0.05,
  inset 0.003, coverage 1.005) was still infeasible at total weight 17.87
  and climbing (sweep_min 0.60 vs required 1.005) when stopped.  The
  trajectory strongly suggests `tau*(4.605) > 18`, i.e. weighted piercing
  cannot prove `S_max(4.60,4.60) <= 17`, and a fortiori not `<= 16`.
- A run at 4.50 (target: total weight `< 17`, which would give a new
  literature-beating `s(17) >= 4.50`; current published bound is
  `s(17) >= (40 sqrt 2 + 19)/17 ~= 4.4452`, Green 2000) reached 16.08 at
  round 2, far from converged.  Open whether `tau*(4.50) < 17`.

## Verdict and possible next steps

- `S_max(4.60,4.60) <= 16` is unreachable by any piercing/weighting/LP-dual
  argument; it would need configuration-space branch-and-bound or a new idea.
- `S_max(4.60,4.60) <= 17` via weighted sets looks unlikely (tau* appears to
  exceed 18 at 4.605) but is not fully settled; the cutting-plane runs were
  stopped before convergence.
- The most promising open target is `tau*(s) < 17` for some `s > 4.4452`:
  any such certified weighted set beats the published `s(17)` lower bound.
  Resume with:

      uv run python scripts/weighted_unavoidable_lp.py --a <s> --b <s> \
        --grid-step 0.05 --grid-margin 0.25 --inset 0.003 --coverage 1.005 \
        --rounds 200 --theta-count 120 --center-step 0.025 \
        --save-cuts build/unavoidable/cuts.npz --out <candidate.json>

  then `scripts/rationalize_weighted_unavoidable.py` and
  `certify-weighted-unavoidable`; feed any certifier failure boxes back via
  `--extra-cuts`.  Column generation (refining candidate point positions near
  active support) should recover some of the 0.05-grid restriction penalty.
- Same machinery applies to `tau*(s) < 18` for `s in (4.50, 4.605)`: any
  certified success improves `S_max` cells in `[4.50, s)` from 18 to 17 and
  gives `s(18) >= s`.
