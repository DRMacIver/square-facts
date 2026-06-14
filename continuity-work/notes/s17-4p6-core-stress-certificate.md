# S17 4.6 Core Stress Certificate Target

This note records the current proof target for excluding the dominant
`S_max(4.6,4.6) >= 17` near-miss basin.  The current committed exact sign
certificate candidate is:

- `continuity-work/certificates/s17-4p6-core-stress.json`;
- `continuity-work/scripts/verify_s17_core_stress_certificate.py`.

It is based on scratch artifacts under `build/search/`, especially:

- `core15-fixed-support-stress-first-quadrant-with-opt.json`;
- `core15-fixed-support-rational-check.json`;
- `s17-nearmiss-signatures-deficit0p02-tol1e-5-anchor-full.json`;
- `core15-rationalized-cancellation-check-den1e4.json`.

The committed verifier checks exact rational coefficient nonnegativity,
denominator positivity, objective negativity, structural derivation of the row
expressions from the selected axes and projection-sign assumptions, stress
sum-to-one, cancellation of all center-coordinate terms, and equality between
the weighted constant term and the listed rational objective.  The row
expressions are encoded in the certificate as sparse affine functions of `1`,
`cos(theta)`, and `sin(theta)`.  The scratch cancellation check remains useful
provenance for how these row expressions were extracted.

## Dominant Near-Miss

The best saved 17-square candidate is
`build/search/nonsmooth-pair-ascent-s17-iter.json`, with minimum margin
approximately `-0.014508245563070288`.  Its geometry consists of:

- a locked 15-square core;
- two appendage squares;
- eight axis-aligned or nearly axis-aligned core squares;
- seven core squares at a common tilted angle near `0.879833293344`.

Deleting the two appendages leaves the same minimum deficit, so the obstruction
is entirely in the 15-square core.

An anchored scan of saved 17-square outputs with deficit cutoff `0.02` found
`103` candidate files and `56` coarse contact clusters.  After optimal
assignment to the best near-miss, all stored candidates were within RMS
distance `0.0183`, and `95` were within RMS distance `0.01`.  The first more
visibly different angle-pattern basin in this scan had deficit about `0.0188`,
substantially worse than the dominant `0.014508` basin.

A more targeted chart-membership diagnostic now checks these saved candidates
against the 13-row stress chart:

```bash
python continuity-work/scripts/scan_s17_core_chart_membership.py \
  --max-anchor-rms 0.01 \
  --out build/search/s17-core-chart-membership-scan-rms0p01.json
```

The scan aligns each 17-square candidate to
`build/search/nonsmooth-pair-ascent-s17-iter.json`, deletes the two appendage
slots, normalizes the remaining core to the structured orientation model, and
checks projection signs and selected-axis compatibility for the certificate
support rows.  With deficit cutoff `0.02` and selected-axis tolerance `1e-4`,
all `95/95` candidates with anchor RMS at most `0.01` pass this signed-chart
compatibility test; tightening to anchor RMS at most `0.001` gives `81/81`.
The worst signed projection over all selected pair rows in the RMS `0.01`
scan is still `0.9846615500733408`, and the maximum selected-axis gap in the
structured normalized chart is `0`.  The worst signed projection occurs for
`build/search/active-raw-s17-all-0.001.json`, with minimum margin about
`-0.01547`.  This is evidence that the local certificate covers the observed
dominant basin, not a rigorous global reduction.

The same diagnostic with a wider deficit cutoff,

```bash
python continuity-work/scripts/scan_s17_core_chart_membership.py \
  --max-deficit 0.06 \
  --out build/search/s17-core-chart-membership-scan-deficit0p06.json
```

currently finds `141` candidates, of which `120` pass and `21` fail.  This
count includes generated secondary-frontier artifacts in the scratch directory,
so it is a frontier-discovery diagnostic rather than the stable dominant-basin
membership check above.  The failures are all farther from the anchor: the
smallest anchor RMS among them is about `0.15492`, and the best minimum margin
among them is only `-0.015964858444188268`.  The best current failing
candidate is
`build/search/disjunctive-active-lp-s17-scipy3-escape2-best.witness.json`;
the original best failing seed was `build/search/scipy-s17-4p6-3.json`, which
at active tolerance `1e-5` has only `5` active pairs and no active boundary
constraints, with many singleton components.  This makes the secondary
frontier a reasonable next chart-generation target, but not part of the locked
15-core basin currently certified.

A first-order disjunctive-active LP escape from this best failing candidate,

```bash
python build/search/disjunctive_active_lp_s17.py \
  --start build/search/scipy-s17-4p6-3.json \
  --mode all --active-tol 0.03 --axis-tol 1e-4 \
  --out build/search/disjunctive-active-lp-s17-scipy3-all.json
```

has positive linearized improvement `t = 0.266283086004459`.  The best finite
step after polishing improves the candidate from minimum margin
`-0.02156475249342904` to `-0.01597638294945658`, but still does not beat the
dominant locked-core near-miss at `-0.014508...`.  A second escape from
`build/search/disjunctive-active-lp-s17-scipy3-all-best.witness.json` gives
another positive linearized direction `t = 0.2479757743109323`, but only
polishes to `-0.015964858444188268`.  These escaped witnesses remain outside
the current signed chart by a single selected-axis mismatch in certificate row
`6` (`12,14` on `L.u`).  They are therefore the current best secondary
chart-generation frontier, not evidence for a valid 17-packing.

Numerical stress diagnostics do not currently make this secondary frontier
look like a near-certificate target.  Running

```bash
python build/search/contact_stress_s17.py \
  --start build/search/disjunctive-active-lp-s17-scipy3-escape2-best.witness.json \
  --mode all --active-tol 0.0002 --axis-tol 1e-4 \
  --out build/search/contact-stress-s17-scipy3-escape2-all-tol2e-4.json

python build/search/contact_stress_s17.py \
  --start build/search/disjunctive-active-lp-s17-scipy3-escape2-best.witness.json \
  --mode all --active-tol 0.02 --axis-tol 1e-4 \
  --out build/search/contact-stress-s17-scipy3-escape2-all-tol0p02.json
```

gives normalized stress residuals `stress_linf = 0.0258260688701` and
`0.0149432944138`, respectively.  These are not close to the exact zero
residual of the locked-core chart.  Combined with the positive disjunctive
escape directions, this suggests the secondary frontier is still movable and
less urgent than a covering argument for the dominant chart.

Full local polishing also does not move this frontier back into the dominant
basin.  Running

```bash
PYTHONPATH=build/search python build/search/polish_far_s17_candidates.py \
  --methods full --maxiter 1800 \
  --out-dir build/search/far-polish-s17-scipy3 \
  build/search/disjunctive-active-lp-s17-scipy3-escape2-best.witness.json \
  build/search/scipy-s17-4p6-3.json
```

changes the escaped witness only from `-0.01596485844418838` to
`-0.015964797020742827`, with anchor RMS essentially unchanged
(`0.1549272554` to `0.1549272590`).  The original `scipy-s17-4p6-3.json`
similarly changes only from `-0.02156475249342904` to
`-0.021564599999323697`.  A chart-membership scan of the two polished outputs
still has `0/2` passing the current signed chart.  This supports treating the
secondary frontier as a separate but lower-quality basin.

## Weighted Survivor Scan

The weighted necessary-point LP is not currently strong enough to certify
`S_max(4.6,4.6) <= 16` or `<= 17` by itself, but it is useful as a survivor
generator.  The candidate
`build/unavoidable/weighted-lp-4p6001-fullgrid-probe13-ipm-inset0-cover1-solve.json`
has total weight `16.991880594603238`.  Therefore any valid 17-square packing
would need weighted coverage sum at most this value, i.e. a total deficit from
`17` of at least `0.008119405396762147`.

The diagnostic

```bash
python continuity-work/scripts/scan_s17_weighted_survivors.py \
  --out build/search/s17-weighted-survivor-scan.json
```

checks saved 17-square near-misses against this weighted point measure and
then compares low-weight-sum survivors with the signed stress chart.  With
deficit cutoff `0.06`, the current scratch set gives `141` candidates, of
which `124` have coverage sum below the total weight.  At geometric margin
floor `-0.015`, all `88/88` low-weight-sum survivors are in the certified
signed chart.  At floor `-0.016`, there are `104` low-weight-sum survivors:
`97` pass the signed chart and `7` fail it.  The best low-weight-sum survivor
is still the dominant near-miss
`build/search/nonsmooth-pair-ascent-s17-iter.json`, with minimum margin
`-0.014508245563070288`, coverage gap `-0.17850042768700902`, and chart
membership true.  The best low-weight-sum chart failure is the secondary
frontier
`build/search/disjunctive-active-lp-s17-scipy3-escape2-best.witness.json`,
with minimum margin `-0.015964858444188268`, coverage gap
`-0.9024157083626356`, and anchor RMS about `0.15493`.

This suggests a concrete proof route: use the weighted point measure to force
any 17-packing into a low-coverage survivor alternative, then certify the
dominant low-coverage alternative by the existing stress chart and either
generate stress charts for the secondary alternatives or prove they are
movable away from validity.  The current scan is only finite evidence; the
missing rigorous step is a continuum covering argument for the low-coverage
regions.

As a direct check on the best secondary low-coverage survivor, running

```bash
PYTHONPATH=build/search python build/search/repair_low_cover_s17.py \
  --candidate build/unavoidable/weighted-lp-4p6001-fullgrid-probe13-ipm-inset0-cover1-solve.json \
  --start build/search/disjunctive-active-lp-s17-scipy3-escape2-best.witness.json \
  --out build/search/repair-low-cover-s17-secondary.json \
  --sigma 0.012 --slack 0 --maxiter 7000 --trials 4
```

keeps the weighted coverage below budget but only improves the geometric
margin from `-0.015964858444188268` to `-0.015964601`; the best true coverage
sum remains `16.089464886`.  A fresh scan with `--max-deficit 0.016` still has
the dominant near-miss as the best low-weight-sum survivor, and still has
`-0.015964858444188268` as the best low-weight-sum chart-failure margin.  The
contact-stress diagnostic on the repaired secondary output gives
`stress_linf = 0.0258260673213` at active tolerance `0.0002`, and
`stress_linf = 0.01516431741` at active tolerance `0.02`.  Thus this branch is
not presently stress-certificate-shaped; the better next attack is to prove a
uniform escape/movability statement for this secondary low-coverage chart, or
to split it until smaller charts become certificate-shaped.

The same secondary branch also remains positively escapable after the
weighted-constrained repair.  Running

```bash
python build/search/disjunctive_active_lp_s17.py \
  --start build/search/repair-low-cover-s17-secondary.json \
  --mode all --active-tol 0.02 --axis-tol 1e-4 \
  --time-limit 60 --polish-iter 500 \
  --try-steps 1e-6 3e-6 1e-5 3e-5 \
  --out build/search/disjunctive-active-lp-s17-secondary-repair.json
```

finds a disjunctive first-order improvement `t = 0.23632180842337852`.
The best finite step improves the margin only to `-0.015964222509132486`,
still with true weighted coverage sum `16.089464886240602`.  A reproducible
one-step continuation from that best witness,

```bash
python build/search/disjunctive_active_lp_s17.py \
  --start build/search/disjunctive-active-lp-s17-secondary-repair-best.witness.json \
  --mode all --active-tol 0.02 --axis-tol 1e-4 \
  --time-limit 60 --polish-iter 350 --try-steps 3e-7 \
  --out build/search/disjunctive-active-lp-s17-secondary-repair-onestep.json
```

again has positive first-order improvement, `t = 0.23335476653077816`, and
polishes to `-0.015964045954765194`, with the same true weighted coverage
sum `16.089464886240602`.  Thus the secondary low-coverage chart is drifting
upward under escape steps but remains separated from the dominant
`-0.014508245563070288` basin by about `0.00146` of margin.

Two more single-step continuations from the same branch show the drift is
real but very slow:

| start | first-order `t` | best polished margin |
| --- | ---: | ---: |
| `disjunctive-active-lp-s17-secondary-repair-best.witness.json` | `0.23335476653077816` | `-0.015964045954765194` |
| `disjunctive-active-lp-s17-secondary-repair-onestep-best.witness.json` | `0.22184620677098568` | `-0.015963969974590264` |
| `disjunctive-active-lp-s17-secondary-repair-onestep2-best.witness.json` | `0.2093203964776438` | `-0.01596393676187957` |

All three best witnesses have the same true weighted coverage sum
`16.089464886240602`, so they remain low-weight-sum survivors.  A fresh
weighted-survivor scan with `--max-deficit 0.016` updates the best
low-weight-sum chart-failure margin to `-0.01596393676187957`; the dominant
certified-chart survivor is still better by about `0.00145569`.

A short chained continuation makes the secondary-branch trend reproducible:

```bash
python continuity-work/scripts/chain_s17_disjunctive_active_lp.py \
  --start build/search/disjunctive-active-lp-s17-secondary-repair-onestep2-best.witness.json \
  --steps 6 --mode all --active-tol 0.02 --axis-tol 1e-4 \
  --time-limit 45 --polish-iter 350 \
  --try-steps 1e-7 3e-7 1e-6 \
  --out-prefix build/search/s17-secondary-chain-20260614 \
  --summary-out build/search/s17-secondary-chain-20260614-summary.json
```

The six additional steps improve the branch from
`-0.015963969974590264` to `-0.01585934675064582`, with first-order
MILP scores still positive (`0.205..0.262`) and active sets of `22..23`
pairs plus `14` boundary rows.  The largest finite jump occurs at chain step
`4`, but the final witness is still far below the dominant chart survivor:
the gap to `-0.014508245563070288` remains about `0.00135110`.  A weighted
survivor scan after the chain,

```bash
PYTHONPATH=continuity-work/scripts \
python continuity-work/scripts/scan_s17_weighted_survivors.py \
  --root build/search --max-deficit 0.016 --top 12 \
  --out build/search/s17-weighted-survivor-scan-after-secondary-chain.json
```

keeps the dominant chart survivor as the best low-sum candidate and updates
the best low-sum chart-failure margin to `-0.01585934675064582`; the final
chain witness has coverage gap `-0.3750758973086903` and anchor RMS about
`0.1562`.  This secondary frontier is therefore not a near-term constructive
route to side `4.6`.  It is more useful as a coverage/chart-generation
obligation: either prove this movable chart cannot reach validity, or cover it
by a separate local obstruction.

## Finite Low-Coverage Pools

Several scratch finite-pool diagnostics test whether the weighted
necessary-point measure plus pairwise compatibility already makes a sampled
17-clique impossible.  These are not continuum certificates, but they help
separate the weighted-covering problem from the local stress problem.

The exact finite-pool checker
`build/search/finite_weighted_clique_s17.py` on
`build/search/combined-probeholes-cutpool1000-pool-s17.json` finds only a
`12`-clique among the `2262` sampled placements:

```text
build/search/finite-weighted-clique-probe13-combined-full.json:
  max_clique_size = 12
  total_weight = 16.991880594603238
  best_target_weight = None
```

The lower-cover subsets give the same maximum clique size:
`finite-weighted-clique-probe13-combined-low2000.json` and
`finite-weighted-clique-probe13-combined-low1500.json` both have
`max_clique_size = 12`; the smaller
`probe-hole-pool-s17-max10` pool has `max_clique_size = 11`.

The threshold-profile diagnostic
`build/search/weighted_bad_profile.py` gives a useful contrast.  On the
cut-pool-only sample `build/search/cutpool2000-pool-s17.json`, the profile
already forces a finite-pool coverage-sum lower bound `17.36`, above the
weighted total.  On the combined probe-hole/cut-pool sample, the same profile
is much weaker, with lower bound `15.725880150984114`, because the combined
pool includes very low-coverage hole placements.  Even there, however, the
maximum compatible sampled set with coverage at most `1.0` has size only `11`,
and with coverage at most `1.1` has size only `12`.

This points to a sharper remaining obligation than a blind 17-square search:
replace the finite pools by a continuum cover of low-coverage placement
regions, then prove that no 17 mutually compatible regions can avoid either
the dominant signed stress chart or the movable secondary charts.  The sampled
pool evidence suggests the compatible low-coverage graph has small cliques,
but the current data do not yet prove this over the continuum.

The scratch coarse-cell cover
`build/search/coarse_cell_weighted_clique_s17.py` is a first attempt at that
continuum step.  In center-coverage mode with `theta_count = 12`,
`center_step = 0.4`, and no compatibility padding, the completed
`build/search/coarse-cell-maxclique-probe13-center-t12-step0p4.json` run
reached its `300000`-call cap with best sampled cell clique size `13`, not
`17`.  A longer rerun with `2000000` calls again reached size `13` and did not
find a larger clique before being stopped, but it was not a completed proof.
The robust-coverage `theta_count = 8`, `center_step = 0.6` run is too coarse:
its large compatibility padding and conservative coverage lower bounds admit a
vacuous `17`-cell clique of total lower-bound weight `0`.  Thus the next useful
implementation step is a sharper interval cell cover: keep conservative
coverage and compatibility, but refine cells adaptively around the low-coverage
hole placements so the robust lower bounds are not washed out.

The adaptive-cell calibration script

```bash
python continuity-work/scripts/probe_s17_adaptive_low_coverage_cells.py \
  --xy-radii 0,0.005,0.01,0.02,0.04,0.06,0.08,0.1 \
  --theta-radii 0,0.005,0.01,0.02,0.04,0.06,0.08,0.1 \
  --out build/search/s17-adaptive-low-coverage-cell-probe-wide.json
```

checks conservative robust coverage on cells centered at the worst weighted
coverage samples and the medium compatible hole set.  In this probe all `21`
sampled low-coverage placements keep positive robust coverage for at least one
nonzero-radius cell, and `20/21` have a nonzero-radius cell with no loss at all
from the center coverage.  The ten worst boundary-hole samples, each with
center coverage `0.5558801509841148`, retain that full lower bound on tested
cells as large as `xy_radius = 0.02`, `theta_radius = 0.04`, and still have a
positive lower bound at much larger tested radii.  Thus the failed coarse
robust cover is not failing because these holes are intrinsically too thin; it
is failing because the global coarse cells are too large and too uniformly
padded.  An adaptive cover can start by using such low-coverage hole centers
as refinement anchors.

The companion compatibility diagnostic

```bash
python continuity-work/scripts/analyze_s17_adaptive_cell_compatibility.py \
  build/search/s17-adaptive-low-coverage-cell-probe-wide.json \
  --choice no-loss \
  --out build/search/s17-adaptive-cell-compatibility-no-loss.json
```

chooses, for each sampled low-coverage placement, the largest tested nonzero
cell that loses no weighted coverage, then builds the padded potential
compatibility graph for those cells.  On the current `20` no-loss cells the
maximum compatible clique has size `10`, with robust weight
`9.81774032907366`.  The threshold profile is also small: cells with robust
lower bound at most `1.0` have compatible maximum `7`, and those with robust
lower bound at most `1.1` have compatible maximum `10`.  Using the largest
positive cells instead keeps all `21` sampled placements but drives many lower
bounds almost to zero; that graph has maximum clique size `11` and is useful
mainly as a warning that refinement cells should preserve no-loss or
near-no-loss coverage, not merely positive coverage.

Auditing these cells against the full combined finite pool shows that the
current anchors are a good start but not yet a cover.  Running

```bash
python continuity-work/scripts/audit_s17_adaptive_cell_pool_coverage.py \
  build/search/s17-adaptive-low-coverage-cell-probe-wide.json \
  --choice no-loss \
  --out build/search/s17-adaptive-cell-pool-coverage-no-loss.json
```

covers `21/32` pool placements with coverage at most `0.56`, `29/58` with
coverage at most `0.8`, and only `39/659` with coverage at most `1.0`.
Using the largest positive cells instead covers `28/32`, `36/58`, and
`70/659` at the same thresholds, but those cells have much weaker robust
weights.  The uncovered `0.5558801509841148` placements are still in the same
boundary-hole family, e.g. near `(x,y,theta) =
(3.1113199763530597, 3.860376877602039, 1.5402530648849957)`.  This gives a
concrete next refinement loop: add uncovered low-coverage pool placements as
new adaptive-cell anchors, keep no-loss or near-no-loss cells where possible,
and rerun the compatibility audit.

One refinement round does most of this.  Feeding the uncovered rows from the
no-loss audit back into
`probe_s17_adaptive_low_coverage_cells.py` gives
`build/search/s17-adaptive-low-coverage-cell-probe-refine2.json`, with `63`
anchors, `59` no-loss cells, and `63` positive cells.  Strict no-loss cells
now cover `31/32` placements with coverage at most `0.56` and `56/58` with
coverage at most `0.8`; the remaining `0.5558801509841148` placement has no
nonzero no-loss cell among the tested radii, but has a near-loss cell with
robust lower bound `0.4843525786582582`, losing only `0.0715275723258566`.

Using the new near-loss choice,

```bash
python continuity-work/scripts/audit_s17_adaptive_cell_pool_coverage.py \
  build/search/s17-adaptive-low-coverage-cell-probe-refine2.json \
  --choice near-loss --max-loss 0.08 \
  --out build/search/s17-adaptive-cell-pool-coverage-refine2-nearloss0p08.json

python continuity-work/scripts/analyze_s17_adaptive_cell_compatibility.py \
  build/search/s17-adaptive-low-coverage-cell-probe-refine2.json \
  --choice near-loss --max-loss 0.08 \
  --out build/search/s17-adaptive-cell-compatibility-refine2-nearloss0p08.json
```

covers all `32/32` pool placements with coverage at most `0.56` and all
`58/58` placements with coverage at most `0.8`.  The resulting `62` near-loss
cells still have maximum compatible clique size only `11`; among cells with
robust lower bound at most `1.0`, the compatible maximum is `9`.  This is not
a continuum proof, but it is the first adaptive-cell round where the very-low
coverage finite pool is completely covered without collapsing the weights.

Adding the uncovered rows from that audit and raising `--keep` to `180` gives
`build/search/s17-adaptive-low-coverage-cell-probe-refine3.json`, with `83`
anchors.  The strict no-loss choice has `77` cells and still covers `31/32`
pool placements with coverage at most `0.56`; the near-loss choice with
`--max-loss 0.08` has `82` cells and covers all `32/32` placements with
coverage at most `0.56`.  The corresponding compatibility report
`build/search/s17-adaptive-cell-compatibility-refine3-nearloss0p08.json`
still has maximum compatible clique size only `11`, with robust clique weight
`9.951740535740239`; among cells with robust lower bound at most `1.0`, the
compatible maximum is `9`.

The LP relaxation diagnostic

```bash
python continuity-work/scripts/lp_s17_adaptive_cell_cover.py \
  build/search/s17-adaptive-cell-compatibility-refine3-nearloss0p08.json \
  --out build/search/s17-adaptive-cell-cover-lp-refine3-nearloss0p08.json
```

separates the pure-LP obstruction from the branch-and-bound clique evidence.
With only pairwise incompatibility constraints the relaxation is useless: it
puts half-mass on many mutually incompatible low cells and has objective
`9.33086787150951`, far below the total point weight
`16.991880594603234`.  Adding the `19` maximal incompatible-family cuts
`sum x_i <= 1` makes the current adaptive-cell relaxation integral.  Under the
model assumption that all placements outside these cells have robust coverage
at least `T`, the family-cut LP lower bounds for 17 placements are:

| outside floor `T` | LP lower bound | gap above total weight |
| --- | ---: | ---: |
| `1.20` | `16.52816358053559` | `-0.4637170140676439` |
| `1.26` | `16.94816358053559` | `-0.04371701406764572` |
| `1.266` | `16.99016358053559` | `-0.0017170140676441292` |
| `1.267` | `16.997163580535588` | `0.005282985932353768` |
| `1.30` | `17.22816358053559` | `0.23628298593235542` |

Thus the current weighted-cell route has a precise next target: build a
continuum adaptive cover proving that every placement not represented by these
low-coverage cells has robust weighted coverage at least about `1.267`, or add
new low-coverage cells/family cuts that lower the required outside floor.  This
does not prove `S_max(4.6,4.6) <= 16`, but it turns the weighted
necessary-point idea into a small LP certificate target rather than a blind
17-square branch-and-bound search.

The next diagnostic tightens the cell compatibility graph itself.  The padded
pair rule used above is deliberately conservative: a pair of cells is kept
compatible whenever the center overlap is smaller than a coarse Lipschitz pad.
For the broader refine4 cell set, the script

```bash
python continuity-work/scripts/tighten_s17_cell_pair_compatibility.py \
  build/search/s17-adaptive-cell-compatibility-refine4-nearloss0p08-floor1p267.json \
  --starts 4 --check-center-margin-below 0.02 \
  --out build/search/s17-adaptive-cell-compatibility-refine4-nearloss0p08-floor1p267-tightpairs.json
```

locally optimizes each borderline pair inside its two cell boxes.  It keeps the
`3030` padded-incompatible pairs and finds `597` additional locally
infeasible pairs among the padded-compatible borderline pairs.  Feeding this
explicit incompatibility list to the LP gives `56` maximal incompatible-family
cuts and, under the same outside-floor model, already clears the weighted
total at `T = 1.267`: the lower bound is `17.494239268549837`, exceeding
`16.991880594603234` by `0.5023586739466026`.  This is not a rigorous
certificate because the pair tightening is local numerical evidence, but it
shows that the earlier gap was largely caused by overly loose pair padding.

A larger refine5 pass seeded from `500` uncovered finite-pool rows produces
`620` anchors and `611` near-loss cells.  It covers `617/659` finite-pool
placements with coverage at most `1.0`, but still only `630/1724` placements
with coverage at most `1.267`; the first uncovered row has coverage
`0.9283919579510735`.  Pair tightening on this larger set finds `8514`
additional locally infeasible pairs and yields `2247` maximal
incompatible-family cuts.  The tightened LP is again below the weighted total
at `T = 1.267`, with lower bound `16.642098512326307`, and crosses only near
`T = 1.337`:

| outside floor `T` | tightened refine5 LP lower bound | gap above total weight |
| --- | ---: | ---: |
| `1.30` | `16.807098512326306` | `-0.1847820822769286` |
| `1.336` | `16.987098512326305` | `-0.0047820822769288895` |
| `1.337` | `16.992098512326304` | `0.0002179177230701157` |

Running

```bash
python continuity-work/scripts/cut_s17_cell_skeleton_lp.py \
  build/search/s17-adaptive-cell-pool-coverage-refine5-nearloss0p08-floor1p267-tightpairs.json \
  --outside-floor 1.267 --max-iterations 8 --starts 4 \
  --out build/search/s17-cell-skeleton-cut-lp-refine5-floor1p267-tightpairs.json
```

finds that all eight selected 12-cell skeletons remain locally infeasible, but
whole-skeleton no-good cuts do not move the objective because there are many
near-equivalent variants.  The next useful cut family is therefore smaller
joint-realizability cuts: isolate two-, three-, or four-cell infeasible cores
inside these repeated skeletons and add those as compatibility cuts, ideally
with interval-certified pair or small-core infeasibility replacing the current
local optimizer.

The first small-core mining pass is implemented by
`continuity-work/scripts/mine_s17_cell_core_cuts.py`.  On the refine5 tightened
graph, the component-first pass over the eight repeated skeletons finds eight
locally infeasible 3-cell cores after only `23` subset checks.  Feeding these
cuts back into the LP changes the selected support but not the lower-bound
value: at outside floor `1.267` the bound remains `16.642098512326307`.  The
new LP optimum becomes fractional, splitting mass across equivalent cells.
A targeted follow-up over the fractional support finds two missed pair cores,
`[39,40]` and `[377,378]`, and a triple-enumeration pass finds `11` additional
3-cell cores.  Combining all `21` mined joint cuts gives only a small lift:
at outside floor `1.267` the lower bound becomes `16.647925686514874`, still
`0.34395490808836016` below the weighted total, and the crossing moves from
about `1.337` to just below `1.336`.

This is useful negative information.  Naive local no-good cuts, even when
shrunk to pairs and triples, do not by themselves recover the refine4
`1.267` target once the broader refine5 low-coverage cover is present.  The
next cut family probably needs to aggregate equivalent local alternatives
into cluster-level constraints, rather than adding many individual small-core
cuts one at a time.

Solving the same relaxation as a binary MILP confirms that the remaining gap
is not only fractional splitting.  With the combined `21` mined small-core
cuts, the integer optimum at outside floor `1.267` is
`16.648217614378332`, only slightly above the LP value and still
`0.34366298022490227` below the weighted total.  The diagnostic

```bash
python continuity-work/scripts/cut_s17_cell_milp_skeletons.py \
  build/search/s17-adaptive-cell-refine5-tightpairs-corecuts-combined.json \
  --outside-floor 1.267 --max-iterations 8 --starts 4 --max-core-size 5 \
  --time-limit 20 \
  --out build/search/s17-adaptive-cell-refine5-tightpairs-milpcuts.json
```

adds two further locally infeasible 3-cell cuts, both variants of the
`robust_lower_sum = 2.55747072007887` obstruction involving the mid-right
cell `161`.  After these cuts the best integer skeleton at `T = 1.267` has
objective `16.661154532702962`, still below the weighted total by
`0.3307260619002719`, and the local feasibility polish finds a positive
minimum separating margin.  Rechecking the same selected 12-cell skeleton with
`8`, `20`, and `50` random restarts gives minimum margins
`0.00026142838974019256`, `0.000316105241564113`, and
`0.000561715568291099`, respectively.

The corresponding integer floor profile after these MILP cuts is:

| outside floor `T` | integer lower bound | gap above total weight |
| --- | ---: | ---: |
| `1.267` | `16.661154532702962` | `-0.3307260619002719` |
| `1.30` | `16.82615453270296` | `-0.16572606190027273` |
| `1.33` | `16.976154532702964` | `-0.015726061900270594` |
| `1.336` | `17.00615453270296` | `0.01427393809972699` |

Thus the current refine5 weighted-cell obstruction has reached a different
frontier: there are locally feasible low-coverage 12-cell skeletons in the
cell model.  To turn the weighted route into an upper-bound proof, the next
cut must express extension capacity, e.g. show that these 12-cell low-coverage
skeletons cannot be completed by the remaining five outside placements, or
replace the broad refine5 cover by coarser cluster variables that retain the
refine4 `T = 1.267` behavior without admitting the new feasible skeleton.

The extension-capacity diagnostic

```bash
python continuity-work/scripts/audit_s17_milp_skeleton_extension.py \
  build/search/s17-adaptive-cell-refine5-tightpairs-milpcuts.json \
  --out build/search/s17-milp-skeleton-extension-refine5-tightpairs.json
```

checks each locally polished MILP skeleton against the combined finite pool.
For all three recorded skeletons in
`build/search/s17-adaptive-cell-refine5-tightpairs-milpcuts.json`, including
the final locally feasible one, the number of sampled pool placements
compatible with all selected squares is `0`, so the sampled extension clique
size is also `0`.

The MILP cutter now has a `--cut-unextendable` mode, which adds a no-good cut
when a locally feasible integer skeleton cannot be extended far enough inside
the finite pool:

```bash
python continuity-work/scripts/cut_s17_cell_milp_skeletons.py \
  build/search/s17-adaptive-cell-refine5-tightpairs-corecuts-combined.json \
  --outside-floor 1.267 --max-iterations 8 --starts 4 --max-core-size 5 \
  --time-limit 20 --cut-unextendable \
  --out build/search/s17-adaptive-cell-refine5-tightpairs-extensioncuts.json
```

This run adds the two earlier local infeasibility cuts plus six
finite-pool-unextendable 12-skeleton cuts.  The best objective remains
`16.661154532702962` at outside floor `1.267`: the MILP keeps finding
near-equivalent unextendable skeletons.  Their unextendable skeleton cuts share
the six cell indices `[104, 301, 382, 401, 569, 600]`; using the polished
positions from the six runs, this common core has sampled extension clique
size only `5` or `6`, while it would need `11` further placements to reach
`17`.  This suggests a stronger next cut family: finite-pool completion cuts
for small common cores or clusters, not just whole selected 12-skeletons.

The bounded miner

```bash
python continuity-work/scripts/mine_s17_extension_capacity_cuts.py \
  build/search/s17-adaptive-cell-refine5-tightpairs-extensioncuts.json \
  --min-size 4 --max-size 6 --min-support 6 --max-cuts 24 \
  --out build/search/s17-adaptive-cell-refine5-tightpairs-capacitycuts.json
```

enumerates the subsets common to all six unextendable skeletons and uses a
greedy coloring of the finite-pool extension graph as a clique upper bound.
It checks `22` common-core candidates and emits `21` sampled capacity cuts.
For example, the stable four-cell anchor `[104, 301, 382, 401]` has extension
clique upper bound `11`, below the `13` placements needed to complete from
four selected cells; the full six-cell common core has upper bound at most
`9`, below the `11` needed.

Feeding these cuts back into the MILP moves the outside-floor `1.267`
objective only slightly, from `16.661154532702962` to
`16.66153934801493`.  The selected integer skeleton shifts to an adjacent
anchor family, replacing the old `[104, 382]` cells by nearby `[102, 381]`
variants.  A follow-up `--cut-unextendable` run on the capacity-cut payload
adds three local infeasible cores involving `[102, 37x/38x, 401]`, then finds
another locally feasible finite-pool-unextendable 12-skeleton at objective
`16.665220039748732`.  Thus sampled completion-capacity cuts are moving the
frontier in the right direction, but the low-cost family has a broad local
cluster of equivalent anchors; a useful next implementation needs to discover
and cut that cluster family systematically rather than only the first common
core.

After changing `mine_s17_extension_capacity_cuts.py` to prioritize candidates
by support, size, and robust-lower sum, a lower-support pass on the shifted
anchor family

```bash
python continuity-work/scripts/mine_s17_extension_capacity_cuts.py \
  build/search/s17-adaptive-cell-refine5-tightpairs-capacity-extensioncuts.json \
  --min-size 4 --max-size 4 --min-support 1 --max-cuts 40 \
  --out build/search/s17-adaptive-cell-refine5-tightpairs-capacitycuts2.json
```

checks the first `40` low-weight four-cell candidates and emits `40` sampled
capacity cuts.  These cuts move the selected skeleton again but not the
objective plateau: at outside floor `1.267` the MILP still has objective
`16.665220039748732`.  A follow-up `--cut-unextendable` run on this payload
finds another locally feasible finite-pool-unextendable 12-skeleton, plus
local infeasible cores such as `[73,559,569]`, `[73,556,569]`, and
`[16,118,296]`; the plateau objective remains unchanged.  The two
unextendable skeletons in that run share the `11` cell indices
`[31,42,73,117,118,157,294,377,382,401,569]`.

The current sampled-capacity picture is therefore a plateau rather than a
single missing cut.  Common-core cuts are valid and move the selected family,
but the low-coverage MILP has many adjacent representatives around the same
objective.  The next useful implementation should probably cluster cells by
geometric role first, then cut completion capacity at the cluster level, rather
than mine individual cell-index cores one support threshold at a time.

The first role-level implementation,
`continuity-work/scripts/mine_s17_role_capacity_cuts.py`, clusters selected
cells by geometry and mines sampled completion-capacity cuts over whole role
groups.  With `--cluster-radius 0.16`, the plateau cells collapse to `18`
roles; expanding each role to all nearby cells is essential, because otherwise
the MILP simply chooses previously unseen neighboring indices such as
`12`, `113`, `165`, and `300`.  Running

```bash
python continuity-work/scripts/mine_s17_role_capacity_cuts.py \
  build/search/s17-adaptive-cell-refine5-tightpairs-extensioncuts.json \
  build/search/s17-adaptive-cell-refine5-tightpairs-capacity-extensioncuts.json \
  build/search/s17-adaptive-cell-refine5-tightpairs-capacity2-extensioncuts.json \
  --cluster-radius 0.16 --min-role-size 4 --max-role-size 6 \
  --min-support 8 --max-cuts 12 \
  --out build/search/s17-adaptive-cell-refine5-role-capacitycuts-expanded.json
```

emits `12` role-capacity cuts.  These cuts give the first noticeable lift in
the sampled weighted-cell MILP: at outside floor `1.267`, the objective rises
from the cell-cut plateau `16.665220039748732` to
`16.678555470253734`; at `T = 1.33`, the integer lower bound is
`16.993555470253717`, just above the weighted total.  A follow-up
`--cut-unextendable` pass remains on the new `16.678555470253734` plateau and
finds local infeasible cores `[24,32,499]`, `[14,32,499]`, and `[16,32,499]`
plus three finite-pool-unextendable skeletons.  Those unextendable skeletons
share the eight cell indices `[73,377,382,499,581,600,601,608]`.

This is the strongest sampled evidence so far that role-level abstractions are
the right scale for the weighted route.  It still does not prove
`S_max(4.6,4.6) <= 16`: the role cuts are finite-pool, heuristic, and there is
another adjacent plateau.  But it has changed the failure mode from a broad
cell-index plateau to a smaller role-cluster frontier near the weighted total.

## Fixed-Support Stress

For the structured 15-core sign chart, the current stress certificate uses the
following 13 selected inequalities.  Pair labels use the selected separating
axis from the left (`L`) or right (`R`) square frame.

| kind | square(s) | side/axis | coefficient at observed angle |
| --- | --- | --- | --- |
| pair | `0,1` | `L.v` | `0.050926085125417714` |
| pair | `1,7` | `L.v` | `0.050926085125417686` |
| pair | `3,4` | `R.u` | `0.07446891720175057` |
| pair | `4,12` | `R.u` | `0.09663348304710545` |
| pair | `7,8` | `R.v` | `0.07991167976469597` |
| pair | `8,13` | `R.v` | `0.07991167976469592` |
| pair | `12,14` | `L.u` | `0.09663348304710541` |
| pair | `13,14` | `L.u` | `0.09663348304710544` |
| boundary | `0` | `top` | `0.05092608512541771` |
| boundary | `3` | `top` | `0.07446891720175056` |
| boundary | `4` | `right` | `0.06158254961118478` |
| boundary | `7` | `left` | `0.061582549611184756` |
| boundary | `13` | `bottom` | `0.12539500232716824` |

With `t = tan(theta/2)`, the rationalized coefficient functions use only a few
repeated numerator/denominator pairs.  The following table lists them as
low-to-high coefficient polynomials in `t`.

| support rows | numerator | denominator |
| --- | --- | --- |
| `0,1`, `1,7`, `boundary 0 top` | `(1625/9596) - (556/2399)t + (1425/4798)t^2 - (1382/2399)t^3 + (3277/9596)t^4` | `(4875/4798) + (1453/4798)t + (5215/2399)t^2 - (2251/4798)t^3 + (3277/4798)t^4` |
| `3,4`, `boundary 3 top` | `(21/32)t^2` | `63/64 + (105/64)t + (21/32)t^2 + (21/64)t^3 + (21/64)t^4` |
| `4,12`, `12,14`, `13,14` | `(14/43)t + (14/43)t^3` | `42/43 + (70/43)t + (28/43)t^2 + (14/43)t^3 + (14/43)t^4` |
| `7,8`, `8,13` | `89/584 + (9/292)t - (9/292)t^2 + (9/292)t^3 - (107/584)t^4` | `267/292 + (499/292)t + (107/146)t^2 + (89/292)t^3 + (107/292)t^4` |
| `boundary 4 right`, `boundary 7 left` | `(89/292)t + (9/146)t^2 - (107/292)t^3` | `267/292 + (499/292)t + (107/146)t^2 + (89/292)t^3 + (107/292)t^4` |
| `boundary 13 bottom` | `21/128 + (21/64)t^2 + (21/128)t^4` | `63/64 + (105/64)t + (21/32)t^2 + (21/64)t^3 + (21/64)t^4` |

For each fixed tilted angle in the first-quadrant structured sign chart, this
support solves the center-cancellation equations with nonnegative
coefficients, normalized to sum to `1`.  Therefore, if all 13 selected margins
were nonnegative, their stress-weighted sum would have to be nonnegative.
Numerically the remaining constant term is instead strictly negative across
the chart.

## One-Variable Check

After substituting `t = tan(theta/2)`, the fitted objective is a
quartic-over-quartic rational function on `0 <= t <= 1`.  The floating fit
rationalizes cleanly with denominator cap `10^4`: up to the common positive
factor `1/163`, the candidate exact objective is

```text
N(t) =
  -7
  -14 t
  +126 t^2
  -196 t^3
  +63 t^4

D(t) =
  105
  +175 t
  +70 t^2
  +35 t^3
  +35 t^4
```

The rationalization error against the floating fit is about `4e-11` for the
objective polynomials and about `7.3e-11` over all coefficient polynomials.
The floating root/critical-point check gives:

- maximum of `N(t)/D(t)` on `[0,1]`: about `-0.01413593496709553`;
- minimum denominator value: about `0.6441717791601121`;
- numerator has no roots in `[0,1]`;
- denominator has no roots in `[0,1]`.

The exact `Fraction` Bernstein sign check for the rationalized polynomials is
more certificate-shaped:

- coefficient nonnegativity and denominator positivity pass on the whole
  interval, with worst exact lower bound `0`;
- objective negativity and denominator positivity pass after splitting
  `[0,1]` into two equal subintervals;
- the worst signed Bernstein lower bound for objective negativity after the
  split is exactly `21/1304`, about `0.016104294478527608`.

The committed verifier now repeats the exact algebraic consistency checks
against the 13 selected inequalities.  It first derives the sparse row
expressions from the support labels, the structured orientation model, and the
encoded projection-sign assumptions, then checks:

- the 13 stress coefficients sum to `1`;
- all `30` center-coordinate coefficients cancel exactly;
- the resulting weighted constant term is exactly the rational objective above.

Thus the committed certificate proves the following local no-go statement:
there is no structured 15-core configuration with `0 <= t = tan(theta/2) <= 1`
in which all 13 selected signed pair/boundary margins are nonnegative.  If
those margins were all nonnegative, their stress-weighted sum would be
nonnegative, but the exact objective check proves that same sum is strictly
negative.

## Certificate Gap

The remaining local-to-global work is to justify that every relevant survivor
of the weighted necessary-point obstruction enters this selected signed-margin
chart, or to generate additional signed-margin charts and stress certificates
for the survivors that do not.  The committed certificate already includes:

- the 13 selected inequalities and sign-chart assumptions;
- exact rational functions for the 13 stress coefficients;
- a proof that the coefficient functions are nonnegative on `0 <= t <= 1`;
- a proof that the weighted constant term is strictly negative on `0 <= t <= 1`;
- a derivation of the boundary and pair row formulas from the support labels;
- a proof that the stress coefficients sum to `1` and cancel all center terms;
- the resulting no-go theorem for the selected signed-margin chart.

The hard remaining step is not this chart's algebra; it is the covering
argument: prove that any valid 17-square packing surviving the weighted
necessary-point obstruction must satisfy one of the certified signed-margin
charts, or produce analogous stress cuts for every other survivor chart.
