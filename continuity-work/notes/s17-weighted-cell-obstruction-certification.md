# S17 weighted-cell obstruction certification targets

This note records the first sampled weighted-cell obstruction crossing for
`S_max(4.6,4.6) >= 17` and the finite obligations that remain before it could
be turned into a proof.

## Constructive near-miss audit

The current saved constructive search artifacts do not contain a valid
17-square contained packing in side `4.6`.  A reproducible scan is:

```bash
python continuity-work/scripts/audit_s17_nearmiss_candidates.py \
  --root build/search \
  --out build/search/s17-nearmiss-candidate-audit.json
```

This finds `211` saved JSON artifacts with `17` square placements and
`0` valid candidates at side `4.6`.  Among nonoverlapping candidates, the
smallest required square side after translation is `4.67553009360455`, from
the Kingbird square-17 family.  Those nonoverlapping side-minimizing candidates
are far from the `4.6` near-miss chart: their anchor RMS distances are about
`0.175`, and they fail the current core-stress chart test.

At the target side `4.6`, the best saved near-miss is
`build/search/nonsmooth-pair-ascent-s17-iter.json`, with minimum pair margin
`-0.014508245563070288`, containment margin `-0.014508242979097474`, and
translated bounding side `4.629016485958189`.  The `95` candidates within RMS
`0.01` of this anchor all pass the current core-stress chart test, and the top
target-side near-misses have RMS distance at most about `3.3e-6`.

This does not prove nonexistence at `4.6`; it only records that the lower-bound
search state has not found a competing valid motif.  It supports keeping the
upper-bound effort focused on the structured `0.014508...` near-miss basin,
while treating the larger `4.6755` Kingbird motif as a separate lower-bound
family rather than a likely route into side `4.6`.

## Reproduction

The current sampled crossing artifact is:

```bash
build/search/s17-adaptive-cell-refine5-role-corecuts8-extensioncuts.json
```

Generate an audit report with:

```bash
python continuity-work/scripts/report_s17_weighted_cell_obstruction.py \
  build/search/s17-adaptive-cell-refine5-role-corecuts8-extensioncuts.json \
  --json-out build/search/s17-weighted-cell-obstruction-report.json \
  --md-out build/search/s17-weighted-cell-obstruction-report.md
```

The report gives:

- cells: `611`;
- incompatibility pairs: `49570`;
- family cuts: `2247`;
- sampled joint cuts: `281`;
- MILP objective at outside floor `1.267`: `17.001139890004193`;
- weighted total: `16.991880594603234`;
- sampled gap: `0.009259295400958933`.

The final MILP selected cells are
`[8, 73, 118, 114, 382, 378, 401, 434, 527, 499, 537, 569]`.

An exact finite-pool clique audit of the earliest high-support four-cell
capacity cuts can be reproduced with:

```bash
python continuity-work/scripts/mine_s17_extension_capacity_cuts.py \
  build/search/s17-adaptive-cell-refine5-tightpairs-extensioncuts.json \
  --min-size 4 --max-size 4 --min-support 6 --max-cuts 8 --exact-clique \
  --out build/search/s17-adaptive-cell-refine5-tightpairs-extensioncuts-exact-capacity-audit.json
```

This exact audit checks `8` of the `15` support-`6` four-cell candidates.  The
sampled exact extension clique ranges are `6..8` where `13` extensions would be
needed, so these early high-support cell-index capacity cuts have at least
five units of finite-pool slack.  In particular, the greedy-coloring bound
`11` for `[104,301,382,401]` drops to exact bound `8`.

The broad role-capacity slack-`1` cuts can be audited with stronger
deterministic coloring orders by:

```bash
python continuity-work/scripts/audit_s17_role_capacity_coloring.py \
  build/search/s17-adaptive-cell-refine5-role-corecuts6-extensioncuts.json \
  --roles '8,9,10,11;7,8,9,10,11' --cluster-radius 0.16 \
  --out build/search/s17-role-capacity-corecuts6-coloring-audit.json

python continuity-work/scripts/audit_s17_role_capacity_coloring.py \
  build/search/s17-adaptive-cell-refine5-role-corecuts7-extensioncuts.json \
  --roles '11,12,13,14' --cluster-radius 0.16 \
  --out build/search/s17-role-capacity-corecuts7-coloring-audit.json
```

For `role-corecuts6`, the role set `[8,9,10,11]` improves from bound range
`10..12` to `9..10`, and `[7,8,9,10,11]` improves from `7..11` to `7..8`.
For `role-corecuts7`, `[11,12,13,14]` improves from `10..12` to `8..9`.
Thus the broad role-capacity cuts previously listed as slack-`1` have
sampled finite-pool slack at least `3` under stronger coloring.

The remaining named support-`1` cell-index capacity cuts can be audited with
the same stronger coloring orders by:

```bash
python continuity-work/scripts/audit_s17_capacity_core_coloring.py \
  build/search/s17-adaptive-cell-refine5-tightpairs-capacity-extensioncuts.json \
  --indices '19,41,116,167;19,41,167,382;19,41,167,401;19,41,116,294' \
  --out build/search/s17-capacity-core-support1-coloring-audit.json
```

The four audited cores improve from original bound range `11..12` to best
bound range `8..9`, while each needs `13` extensions.  Their sampled
finite-pool slack is therefore `4..5`, so the remaining named support-`1`
cell-index cuts also appear non-fragile under stronger coloring.

## Pure LP rank-cut audit

The current sampled crossing is an integer-cell obstruction, not yet a pure LP
obstruction.  Running the LP relaxation on the same final cut set gives:

```bash
python continuity-work/scripts/lp_s17_adaptive_cell_cover.py \
  build/search/s17-adaptive-cell-refine5-role-corecuts8-extensioncuts.json \
  --outside-floors 1.267,1.3,1.33,1.337,1.35 \
  --out build/search/s17-final-role-corecuts8-lp-profile.json
```

At outside floor `1.267`, the family/joint-cut LP objective is
`16.713376144632726`, with gap `-0.2785044499705087` to the weighted total.
The LP has outside mass `5`, cell mass `12`, and `22` fractional cells.
Thus the present proof-mined crossing still uses integrality.

There is nevertheless a branchless strengthening target.  The initial LP
support has mass `12`, but its integer rank under the existing family and
joint cuts is only `11`; equivalently, the valid linear cut
`sum_{i in support} x_i <= 11` separates that LP optimum.  This can be mined
with:

```bash
python continuity-work/scripts/separate_s17_lp_support_rank_cuts.py \
  build/search/s17-adaptive-cell-refine5-role-corecuts8-extensioncuts.json \
  --outside-floor 1.267 \
  --thresholds 0.925,0.95 \
  --max-cuts-per-iteration 3 \
  --max-iterations 40 \
  --out build/search/s17-role-corecuts8-lp-mixed-rank-cuts40.json
```

The first iteration adds the support-rank cut above and two low-coverage
threshold rank cuts:

- cells with `robust_lower <= 0.925`: LP mass `7.25`, integer rank `7`;
- cells with `robust_lower <= 0.95`: LP mass `8.25`, integer rank `8`.

After `40` iterations the script has added `40` support-rank cuts and `2`
threshold-rank cuts, but the LP gap is still `-0.2753307830695597`.  This
shows that raw support-rank cuts separate many alternate optima but do not
close the low-cost plateau.  The more promising pure-LP variant is therefore
to certify broader threshold or role-quotient rank profiles, rather than to
keep adding one support cut per fractional optimum.

A denser global threshold-profile run rules out the simplest version of that
idea.  Running

```bash
python continuity-work/scripts/separate_s17_lp_support_rank_cuts.py \
  build/search/s17-adaptive-cell-refine5-role-corecuts8-extensioncuts.json \
  --outside-floor 1.267 \
  --thresholds 0.7,0.75,0.8,0.825,0.85,0.875,0.9,0.925,0.95,0.975,1.0 \
  --max-cuts-per-iteration 4 \
  --max-iterations 16 \
  --time-limit 20 \
  --out build/search/s17-role-corecuts8-lp-global-threshold-rank-cuts16.json
```

adds only three global threshold-rank cuts: the previous
`robust_lower <= 0.925` and `<= 0.95` cuts, plus the trivial whole-cell
`robust_lower <= 1.0` rank cut.  The LP gap improves only to
`-0.2697205714681772`, after which the separator again emits one-off support
rank cuts with mass `12` and rank `11`.  At the final optimum the global
threshold sets are all slack; for example, `robust_lower <= 0.9` carries LP
mass `5.3125` against integer rank `7`, and `robust_lower <= 0.975` carries
mass `8.125` against rank `9`.  Thus a branchless proof cannot be just a
cumulative low-coverage rank profile; it needs geometry-sensitive aggregate
constraints that distinguish which low-coverage roles are used together.

A nearest-side/coverage-band variant gives a slightly stronger but still
bounded result.  The separator
`continuity-work/scripts/separate_s17_lp_side_band_cuts.py` groups cells by
the boundary side nearest to the represented placement and by robust-coverage
thresholds, then tests every side subset and threshold for rank violations.
Running

```bash
python continuity-work/scripts/separate_s17_lp_side_band_cuts.py \
  build/search/s17-adaptive-cell-refine5-role-corecuts8-extensioncuts.json \
  --outside-floor 1.267 \
  --thresholds 0.7,0.8,0.85,0.9,0.925,0.95,0.975,1.0 \
  --max-side-subset-size 4 \
  --max-iterations 8 \
  --max-cuts-per-iteration 6 \
  --time-limit 12 \
  --out build/search/s17-side-band-rank-cuts8.json
```

adds four cuts in two iterations.  Two are the same global threshold cuts
`robust_lower <= 0.925` and `<= 0.95`; the third is the whole-cell rank cut
`robust_lower <= 1.0`; the only genuinely side-sensitive cut is
`nearest_side in {left,bottom,top}` with `robust_lower <= 1.0`, whose LP mass
is `9.090909090909092` against integer rank `9`.  After these cuts the LP
gap is `-0.2697205714681772`, and the remaining best side-band candidates are
slack: e.g. right-side `robust_lower <= 0.925` has mass `1.9375` against rank
`2`, and right+bottom at the same threshold has mass `3.9375` against rank
`4`.  Thus nearest-boundary side assignment is also too weak as a standalone
branchless aggregate, though it identifies an all-but-right side plateau that
could be useful if coupled to extension capacity or stress-chart membership.

The capacity cuts that make the sampled MILP cross are genuinely active, not
just redundant proof-mining debris.  The report
`continuity-work/scripts/report_s17_capacity_side_profiles.py`, run as

```bash
python continuity-work/scripts/report_s17_capacity_side_profiles.py \
  build/search/s17-adaptive-cell-refine5-role-corecuts8-extensioncuts.json \
  --milp-report build/search/s17-weighted-cell-obstruction-report.json \
  --json-out build/search/s17-capacity-side-profile-report.json \
  --md-out build/search/s17-capacity-side-profile-report.md
```

finds `17` tight completion-capacity cuts at the final sampled MILP support:
`5/61` cell-index capacity cuts and `12/72` role-capacity cuts.  For
comparison, only `6/80` local infeasible MILP cores, `1/2` pair cores,
`1/11` triple cores, and `4/11` sampled role-local cores are tight; the
`36` whole-skeleton unextendability cuts are not tight at the final support.
The tight cell-index capacity cuts already mix sides, with aggregate side
counts left `6`, right `5`, top `9`, and no bottom; the tight role-capacity
cuts are broader and mix all sides, with aggregate side counts bottom `79`,
left `68`, right `348`, top `196`.  Their coverage bands are also mixed:
role-capacity tight supports include `130` cells at `robust_lower <= 0.8`,
`191` in `(0.8,0.9]`, `45` in `(0.9,0.95]`, and `323` above `0.975`.
This explains why standalone side-band rank cuts stall: the useful sampled
obstruction is not "too many low cells on one side", but "these mixed side
roles leave too little extension capacity".  The next branchless target should
therefore couple side/band profiles to an extension-capacity inequality, or
replace sampled capacity cuts by local stress-chart membership cuts for the
same mixed profiles.

A reduced-cut scenario report narrows the sampled proof target further.  Run

```bash
python continuity-work/scripts/report_s17_reduced_cut_core.py \
  build/search/s17-adaptive-cell-refine5-role-corecuts8-extensioncuts.json \
  --milp-report build/search/s17-weighted-cell-obstruction-report.json \
  --milp-time-limit 20 \
  --out build/search/s17-reduced-cut-core-report.json
```

The final MILP support has only `29` tight joint cuts, but keeping just those
tight cuts gives MILP gap `-0.30779348685747365`; the obstruction is not
concentrated in the active constraints of the final selected support.  Keeping
tight capacity cuts plus all local cuts improves to gap
`-0.16223826566596955`, while keeping all capacity cuts plus only tight local
cuts gives gap `-0.27560615121914367`.  The sampled crossing is recovered
exactly by keeping all capacity cuts and all local cuts: `245` cuts total,
with MILP gap `0.009259295400674716`.  Adding back the `36`
whole-skeleton unextendability cuts changes nothing material.  Therefore the
current sampled proof target is the union of reusable local infeasibility
families and reusable completion-capacity families; whole-skeleton no-good
cuts are historical search scaffolding and can be ignored for certification.

A source-level sensitivity report sharpens which parts of that `245`-cut
target are load-bearing.  Run

```bash
python continuity-work/scripts/report_s17_cut_source_sensitivity.py \
  build/search/s17-adaptive-cell-refine5-role-corecuts8-extensioncuts.json \
  --milp-time-limit 12 \
  --out build/search/s17-cut-source-sensitivity.json
```

This solves `74` provenance-drop scenarios with no MILP failures.  The
local/capacity baseline reproduces the reduced-cut gap
`0.009259295400674716`.  Dropping all `finite_pool_role_capacity` cuts gives
gap `-0.31827341399498366`; dropping the `20` role-capacity cuts sourced from
`s17-adaptive-cell-refine5-role-capacity-extensioncuts.json` alone gives gap
`-0.28113778871117034`.  The mixed-source tightpairs role-capacity block is
also essential: dropping its `12` role-capacity cuts gives gap
`-0.03446304195775696`, and dropping the `20` role-capacity cuts from
`role-corecuts7` gives gap `-0.011045714455658384`.  Among local families,
the broad `local_infeasible_milp_core`, `local_infeasible_core`, and
`local_infeasible_pair_core` pools are redundant against this baseline, while
the `11` `sampled_role_local_infeasible_core` cuts are load-bearing: dropping
that family gives gap `-0.07774893589929732`, and dropping only the two cuts
sourced from `role-corecuts5` gives gap `-0.037362682946934456`.  Dropping the
`11` triple cores still leaves a positive gap `0.0025532366684508645`.  Thus
the smallest proof-facing target is not "all local cuts"; it is the
role-capacity completion inequalities plus a handful of sampled role-local
exclusions, with most one-off local MILP cores now looking like redundant
search debris.

A greedy source-block reduction makes that target smaller still.  Run

```bash
python continuity-work/scripts/report_s17_compact_role_capacity_core.py \
  build/search/s17-adaptive-cell-refine5-role-corecuts8-extensioncuts.json \
  --milp-time-limit 12 \
  --out build/search/s17-compact-role-capacity-core.json
```

The initial coherent subset keeps only `finite_pool_role_capacity` and
`sampled_role_local_infeasible_core`: `83` cuts total, with MILP gap
`0.002553236669253778`.  Greedy source-block deletion first removes the
`20` role-capacity cuts sourced from `role-corecuts6`, then removes three
single sampled role-local cuts sourced from `role-corecuts`,
`role-corecuts3`, and `role-capacity-thirdpass`.  The resulting `60`-cut
sampled target has `52` role-capacity cuts and `8` sampled role-local cuts,
with LP gap still `-0.2785044499705087` but integer gap
`0.002341893820787533`.  In the final greedy round, every remaining
source-block deletion makes the integer gap nonpositive; the most damaging
remaining blocks are the `20` role-capacity cuts from `role-capacity`
(`-0.2940747070357972`), the `20` role-capacity cuts from `role-corecuts7`
(`-0.07208342270197932`), the mixed-source `12` tightpairs role-capacity
block (`-0.04058214466785515`), and the sampled role-local pairs from
`role-corecuts2`, `role-corecuts5`, and `role-capacity-fourthpass`.  This
does not make the obstruction a proof, but it leaves a compact sampled
certificate skeleton whose remaining obligations are all role-completion or
role-local, not generic local-polish debris.

The compact core's internal structure can be summarized with:

```bash
python continuity-work/scripts/report_s17_compact_core_structure.py \
  build/search/s17-adaptive-cell-refine5-role-corecuts8-extensioncuts.json \
  build/search/s17-compact-role-capacity-core.json \
  --role-capacity-coloring-audit build/search/s17-all-role-capacity-coloring-audit.json \
  --role-local-coverage-audit build/search/s17-role-local-core-coverage.json \
  --json-out build/search/s17-compact-core-structure.json \
  --md-out build/search/s17-compact-core-structure.md
```

The `52` role-capacity cuts split into three source blocks.  The first is a
`20`-cut consecutive role ladder from `role-capacity-extensioncuts`, with role
counts `4:8, 5:8, 6:4`, support `3`, and `8` cuts tight at the compact final
support.  The second is a `12`-cut consecutive tightpairs ladder, with role
counts `4:7, 5:5`, support `9`, and `2` tight cuts.  The third is a `20`-cut
mostly gapped ladder from `role-corecuts7`, with role counts `4:8, 5:7, 6:5`,
support `6`, and no cuts tight at the compact final support.  The active
role-capacity spine is therefore almost entirely consecutive roles, especially
the intervals `[5,6,7,8]`, `[6,7,8,9]`, `[7,8,9,10]` and their five-role
extensions.  Intersecting the compact core with the source-aware coloring
audit matches all `52` role-capacity cuts and gives strengthened slack range
`4..9`, with distribution `{4:1, 5:5, 6:16, 7:18, 8:5, 9:7}`.  The weakest
remaining capacity cut is the gapped `role-corecuts7` interval
`[11,12,13,14]`, position `254`, with strengthened slack range `[4,5]`;
the weakest consecutive cuts have slack at least `5`.  Thus role-capacity is
structurally essential in the MILP but not the numerically fragile part of the
sampled certificate.

The `8` sampled role-local cuts are seven distinct role triples:
`[0,1,2]`, `[0,3,8]`, `[1,5,9]`, `[2,4,5]` twice, `[1,5,8]`, `[0,2,4]`,
and `[0,1,3]`; four of these cuts are tight at the compact final support.
Intersecting with the exact-triple coverage audit matches all `8` compact
role-local cuts.  They contain `15295` role triples, of which existing pair
edges or exact small-core certificates cover `5701`, leaving `9594`
uncovered.  The residual is sharply concentrated: position `280`, roles
`[0,1,3]`, leaves `7599/11136` triples uncovered, and position `195`, roles
`[0,2,4]`, leaves `1720/2200` uncovered.  Together those two cuts account for
`9319` of the `9594` compact uncovered triples.  These are also among the
role-box signed-axis failures already recorded below, so the next proof
conversion should target a new uniform argument for those two role products
plus the three role-capacity ladders, rather than the original generated
joint-cut pool.

A sampled completion-capacity probe gives a promising replacement for the
failed role-local proof format.  Instead of asking whether each uncovered
role triple is locally infeasible by itself, it fixes representative cells for
one uncovered triple and asks whether the finite pool can still add the `14`
extensions needed to reach `17` squares.  Run

```bash
python continuity-work/scripts/report_s17_role_local_completion_capacity.py \
  build/search/s17-adaptive-cell-refine5-role-corecuts8-extensioncuts.json \
  --definition-artifact build/search/s17-adaptive-cell-refine5-role-capacity-secondpass-extensioncuts2.json \
  --definition-artifact build/search/s17-adaptive-cell-refine5-role-corecuts-extensioncuts.json \
  --definition-artifact build/search/s17-adaptive-cell-refine5-role-corecuts2-extensioncuts.json \
  --definition-artifact build/search/s17-adaptive-cell-refine5-role-corecuts3-extensioncuts.json \
  --definition-artifact build/search/s17-adaptive-cell-refine5-role-corecuts4-extensioncuts.json \
  --definition-artifact build/search/s17-adaptive-cell-refine5-role-corecuts5-extensioncuts.json \
  --definition-artifact build/search/s17-adaptive-cell-refine5-role-capacity-thirdpass-extensioncuts.json \
  --definition-artifact build/search/s17-adaptive-cell-refine5-role-capacity-fourthpass-extensioncuts.json \
  --certified-cores build/search/s17-all-local-core-examples-interval-depth34.json \
  --positions 154,168,169,185,194,195,279,280 \
  --sample-limit 32 \
  --out build/search/s17-role-local-completion-capacity-compact8-sample32.json
```

All `8/8` compact role-local cuts are sampled completion-blocked.  The
finite-pool extension upper-bound ranges are `[7,7]`, `[11,11]`, `[9,9]`,
`[8,9]`, `[9,9]`, `[10,11]`, `[10,10]`, and `[9,10]`, respectively, while
each triple would need `14` extensions.  The two dominant residuals remain
well below the threshold: position `195` has sampled bound range `[10,11]`
over `64` samples, and position `280` has `[9,10]` over `64` samples
(`build/search/s17-role-local-completion-capacity-195-280-sample64.json`).
This is not a continuum proof, but it changes the likely proof object: the
role-local layer may be certifiable as a role-triple completion-capacity
statement rather than as standalone local infeasibility of every role triple.

The six smaller compact role-local residuals are cheap enough to check
exhaustively over their uncovered triples:

```bash
python continuity-work/scripts/report_s17_role_local_completion_capacity.py \
  build/search/s17-adaptive-cell-refine5-role-corecuts8-extensioncuts.json \
  --definition-artifact build/search/s17-adaptive-cell-refine5-role-capacity-secondpass-extensioncuts2.json \
  --definition-artifact build/search/s17-adaptive-cell-refine5-role-corecuts-extensioncuts.json \
  --definition-artifact build/search/s17-adaptive-cell-refine5-role-corecuts2-extensioncuts.json \
  --definition-artifact build/search/s17-adaptive-cell-refine5-role-corecuts3-extensioncuts.json \
  --definition-artifact build/search/s17-adaptive-cell-refine5-role-corecuts4-extensioncuts.json \
  --definition-artifact build/search/s17-adaptive-cell-refine5-role-corecuts5-extensioncuts.json \
  --definition-artifact build/search/s17-adaptive-cell-refine5-role-capacity-thirdpass-extensioncuts.json \
  --definition-artifact build/search/s17-adaptive-cell-refine5-role-capacity-fourthpass-extensioncuts.json \
  --certified-cores build/search/s17-all-local-core-examples-interval-depth34.json \
  --positions 154,168,169,185,194,279 \
  --sample-limit 0 \
  --out build/search/s17-role-local-completion-capacity-compact6-exhaustive.json
```

This checks all `275` uncovered triples in those six cuts and again blocks
all of them.  The extension-bound ranges are `[7,7]`, `[11,11]`, `[9,9]`,
`[8,9]`, `[9,9]`, and `[10,10]`, with minimum slack `3`.  Thus, within the
sampled finite-pool model, the only non-exhausted role-local completion
capacity questions are the two dominant products: position `195` with `1720`
uncovered triples and position `280` with `7599`.

The two dominant products are also finite-pool exhausted using the same
diagnostic's bitset-accelerated mode:

```bash
python continuity-work/scripts/report_s17_role_local_completion_capacity.py \
  build/search/s17-adaptive-cell-refine5-role-corecuts8-extensioncuts.json \
  --definition-artifact build/search/s17-adaptive-cell-refine5-role-capacity-secondpass-extensioncuts2.json \
  --definition-artifact build/search/s17-adaptive-cell-refine5-role-corecuts-extensioncuts.json \
  --definition-artifact build/search/s17-adaptive-cell-refine5-role-corecuts2-extensioncuts.json \
  --definition-artifact build/search/s17-adaptive-cell-refine5-role-corecuts3-extensioncuts.json \
  --definition-artifact build/search/s17-adaptive-cell-refine5-role-corecuts4-extensioncuts.json \
  --definition-artifact build/search/s17-adaptive-cell-refine5-role-corecuts5-extensioncuts.json \
  --definition-artifact build/search/s17-adaptive-cell-refine5-role-capacity-thirdpass-extensioncuts.json \
  --definition-artifact build/search/s17-adaptive-cell-refine5-role-capacity-fourthpass-extensioncuts.json \
  --certified-cores build/search/s17-all-local-core-examples-interval-depth34.json \
  --positions 195 \
  --sample-limit 0 \
  --fast-pool-bounds \
  --out build/search/s17-role-local-completion-capacity-pos195-exhaustive-fast.json

python continuity-work/scripts/report_s17_role_local_completion_capacity.py \
  build/search/s17-adaptive-cell-refine5-role-corecuts8-extensioncuts.json \
  --definition-artifact build/search/s17-adaptive-cell-refine5-role-capacity-secondpass-extensioncuts2.json \
  --definition-artifact build/search/s17-adaptive-cell-refine5-role-corecuts-extensioncuts.json \
  --definition-artifact build/search/s17-adaptive-cell-refine5-role-corecuts2-extensioncuts.json \
  --definition-artifact build/search/s17-adaptive-cell-refine5-role-corecuts3-extensioncuts.json \
  --definition-artifact build/search/s17-adaptive-cell-refine5-role-corecuts4-extensioncuts.json \
  --definition-artifact build/search/s17-adaptive-cell-refine5-role-corecuts5-extensioncuts.json \
  --definition-artifact build/search/s17-adaptive-cell-refine5-role-capacity-thirdpass-extensioncuts.json \
  --definition-artifact build/search/s17-adaptive-cell-refine5-role-capacity-fourthpass-extensioncuts.json \
  --certified-cores build/search/s17-all-local-core-examples-interval-depth34.json \
  --positions 280 \
  --sample-limit 0 \
  --fast-pool-bounds \
  --out build/search/s17-role-local-completion-capacity-pos280-exhaustive-fast.json
```

Position `195` has extension-bound range `[10,11]` over all `1720` uncovered
triples, and position `280` has range `[9,10]` over all `7599`.  Combining
these with the six smaller exhaustive checks, every one of the `9594` compact
uncovered role-local triples is blocked in the sampled finite-pool completion
model, with minimum slack `3`.  This is still not a continuum certificate, but
it means the compact sampled obstruction now has a coherent finite model:
role-capacity ladders for broad completion constraints, and role-local cuts
explained by triple-plus-completion capacity rather than local infeasibility.

A consolidated finite-model cross-check is:

```bash
python continuity-work/scripts/report_s17_compact_finite_model.py \
  --compact-core build/search/s17-compact-role-capacity-core.json \
  --structure build/search/s17-compact-core-structure.json \
  --role-local-completion build/search/s17-role-local-completion-capacity-compact6-exhaustive.json \
  --role-local-completion build/search/s17-role-local-completion-capacity-pos195-exhaustive-fast.json \
  --role-local-completion build/search/s17-role-local-completion-capacity-pos280-exhaustive-fast.json \
  --json-out build/search/s17-compact-finite-model.json \
  --md-out build/search/s17-compact-finite-model.md
```

This report checks seven finite-model conditions: the compact MILP gap is
positive, the compact core has `60` cuts, every compact role-capacity cut is
matched by the coloring audit, role-capacity slack is positive, every compact
role-local uncovered triple is checked, every checked role-local triple is
completion-blocked, and role-local slack is positive.  All `7/7` checks pass.
The consolidated status is: `52/52` capacity cuts matched with slack range
`[4,9]`; `9594/9594` compact role-local uncovered triples checked with
minimum slack `3`; compact MILP gap `0.002341893820787533`.  This is the
current finite obstruction model that any continuum/interval proof should try
to replace.

The first role-expanded variant is better but still not enough.  Running:

```bash
python continuity-work/scripts/separate_s17_lp_support_rank_cuts.py \
  build/search/s17-adaptive-cell-refine5-role-corecuts8-extensioncuts.json \
  --outside-floor 1.267 \
  --support-expand-radii 0.04,0.08,0.12,0.16 \
  --thresholds 0.925,0.95 \
  --max-cuts-per-iteration 3 \
  --max-iterations 24 \
  --out build/search/s17-role-corecuts8-lp-role-expanded-rank-cuts24.json
```

adds `9` role-expanded support-rank cuts and `1` threshold-rank cut before the
configured candidate family has no further violation.  The first LP support
expands to `220` cells at radius `0.16`, still with LP mass `12` and integer
rank `11`; the same rank `11` persists for radii `0.04`, `0.08`, `0.12`, and
`0.16`.  After these cuts the LP gap improves to
`-0.2561067428838335`, and the final LP support has rank `12` with mass
`11.992125984251969`.  Thus role-expanded rank cuts are a more robust linear
certificate target than one-off support cuts, but this particular candidate
family also exhausts far short of the weighted total.

A role-band variant tests the aggregate plateau more directly by intersecting
expanded LP-support roles with low-coverage bands:

```bash
python continuity-work/scripts/separate_s17_lp_support_rank_cuts.py \
  build/search/s17-adaptive-cell-refine5-role-corecuts8-extensioncuts.json \
  --outside-floor 1.267 \
  --thresholds 0.925,0.95 \
  --support-expand-radii 0.04,0.08,0.12,0.16,0.24,0.32 \
  --role-band-radii 0.04,0.08,0.12,0.16,0.24,0.32 \
  --role-band-thresholds 0.925,0.95,1.0,1.1,1.2,1.267 \
  --max-cuts-per-iteration 3 \
  --max-iterations 24 \
  --out build/search/s17-role-corecuts8-lp-role-band-mixed-rank-cuts24.json
```

This adds `12` unique cuts before the configured candidate family has no
further violation, including role-band cuts for the `robust_lower <= 0.95`
plateau.  The final LP gap is still `-0.25610674288384416`, essentially the
same as the first role-expanded run.  At the final optimum the best role-band
candidates have zero violation: the `robust_lower <= 0.95` role bands carry
LP mass `8` and integer rank `8`, while the full support has mass about
`11.99213` and rank `12`.  This rules out the simple
support-role/coverage-band rank family as the missing branchless certificate;
the next pure-LP attempt needs a different aggregate inequality, not just a
larger neighborhood or a coarser coverage band around the current support.

A global role-partition variant gives the same negative signal without
conditioning on the current support.  The separator
`continuity-work/scripts/separate_s17_lp_role_partition_cuts.py` partitions
all `611` adaptive cells into geometric roles at several radii, then tests
whether the current LP puts more mass in any role, or in any union of a few
occupied roles, than the integer rank of that union under the existing family
and joint cuts.  Running

```bash
python continuity-work/scripts/separate_s17_lp_role_partition_cuts.py \
  build/search/s17-adaptive-cell-refine5-role-corecuts8-extensioncuts.json \
  --outside-floor 1.267 \
  --radii 0.04,0.08,0.12,0.16 \
  --union-sizes 1,2,3 \
  --max-roles-for-unions 12 \
  --max-iterations 8 \
  --max-cuts-per-iteration 6 \
  --time-limit 10 \
  --out build/search/s17-role-partition-union-rank-cuts8.json
```

finds no violated cuts at the base LP optimum.  The partition role counts are
`87`, `64`, `62`, and `57` for radii `0.04`, `0.08`, `0.12`, and `0.16`.
The script checks `963` occupied role/role-union candidates; the strongest
ones are exactly tight rather than separating, e.g. three-role unions at
radii `0.08`, `0.12`, and `0.16` have LP mass `3` and integer rank `3`, and
two-role unions have mass `2` and rank `2`.  Single-role cuts are also only
tight or slack.  Thus the branchless gap is not caused by overfilling a small
geometric role quotient; any missing linear certificate has to couple roles
with additional structure such as order, side assignment, extension capacity,
or stress-chart membership.

Graph-only stable-set strengthening also appears exhausted at this level.  The
odd-cycle separator

```bash
python continuity-work/scripts/separate_s17_lp_odd_cycle_cuts.py \
  build/search/s17-adaptive-cell-refine5-role-corecuts8-extensioncuts.json \
  --outside-floor 1.267 \
  --max-iterations 24 \
  --max-cuts-per-iteration 8 \
  --out build/search/s17-role-corecuts8-lp-odd-cycle-from-base.json
```

finds `0` violated odd-cycle cuts at the base family/joint-cut LP optimum,
where the gap is still `-0.2785044499705087`.  Running the same separator
after the role-band rank cuts also finds `0` violations at gap
`-0.25610674288384416`.  Thus the remaining branchless gap is not caused by
missing elementary stable-set odd-cycle inequalities in the cell
incompatibility graph; it needs joint geometric inequalities beyond graph
cliques and odd cycles.

A direct high-mass local-core separator also gives a bounded negative result.
It enumerates small subsets of the fractional LP support whose current LP mass
would violate a cut `sum x_i <= k - 1`, then runs the same local geometric
feasibility polish used by the skeleton core miner:

```bash
python continuity-work/scripts/separate_s17_lp_local_core_cuts.py \
  build/search/s17-role-corecuts8-lp-role-band-mixed-rank-cuts24.json \
  --outside-floor 1.267 \
  --min-core-size 3 \
  --max-core-size 6 \
  --max-candidates-per-size 120 \
  --max-checks-per-iteration 120 \
  --max-cuts-per-iteration 4 \
  --max-iterations 4 \
  --starts 16 \
  --out build/search/s17-role-corecuts8-lp-local-core6-after-role-band.json
```

After the role-band cuts this checks all `114` mass-violating candidate cores
of sizes `3..6` and finds `0` locally infeasible cuts.  The most violated
triple `[41,161,382]` has LP mass about `2.60236`, but the local polish finds
positive margin about `0.02935`.  Running the same diagnostic on the base
artifact also finds `0` cuts at gap `-0.2785044499705087`.  Thus the current
fractional face is not removed by small high-mass local core cuts; any next
geometric LP cut should probably use broader role-completion or continuum
cover structure rather than another local infeasible subset separator.

## Adaptive reweighting audit

A different branchless idea is to re-optimize the weighted necessary-point
weights against the currently observed bad cell-LP patterns, instead of
holding the original weights fixed.  The finite diagnostic is:

```bash
python continuity-work/scripts/reweight_s17_lp_patterns.py \
  --no-weight-payload-cuts \
  --total-cap 16.9995 \
  --sweep \
  --theta-count 180 \
  --center-step 0.02 \
  --out build/search/s17-lp-pattern-reweighted-cap16p9995-basecuts.json
```

Using only the base `weighted-lp-4p6001-cuts.npz` cut pool, this finds weights
with total `16.9995`, sampled cut-pool minimum `1`, and positive margin
`0.0002728205003075834` over the `44` observed cell-LP patterns.  The margin
crosses zero between total caps `16.9994` and `16.9995`.  This says the fixed
weights are not intrinsically optimal for the cell obstruction: reweighting can
almost balance the sampled bad LP face while keeping total below `17`.

However, this is not yet a viable certificate.  The same run's coarse sweep
finds `3000` new low-coverage samples, with worst sampled coverage only
`0.22156630067567717`; the reweighting has overfit the base cut pool.  If the
stored payload `extra_cuts` and `worst_cuts` are included, the same cap gives
margin `-0.892645957967`, and even cap `17` gives margin
`-0.882821985209`.  The fuller finite cut set only turns positive between
caps `17` and `17.2`, which is too high for an `S_max < 17` certificate.

The useful next variant is therefore an iterative three-way cutting plane:
alternate reweighting, low-coverage placement separation, and cell-pattern
separation, while constraining total below `17`.  A one-shot reweighting
against the current LP patterns is informative but too unstable.

The first iterative version of that three-way loop is:

```bash
python continuity-work/scripts/iterate_s17_reweighting_cuts.py \
  --no-weight-payload-cuts \
  --cell-relaxation build/search/s17-role-corecuts8-lp-role-expanded-rank-cuts24.json \
  --total-cap 16.9995 \
  --iterations 5 \
  --theta-count 120 \
  --center-step 0.03 \
  --sweep-cap 1000 \
  --add-placement-cuts 80 \
  --out build/search/s17-iterative-reweight-basecuts-5.json
```

The base-cut run starts with the positive one-shot margin above, but the cell
separator immediately finds a much worse pattern: objective
`15.018162584459454`, gap `-1.9813374155405477`, using `8` cells and outside
mass `9`.  After adding `80` low-coverage placement cuts and that pattern, the
next reweighting has margin `-0.788541333396259`; after the second batch of
placement cuts and another cell pattern, the reweighting LP is infeasible at
cap `16.9995`.

With the stored payload cuts included, the same loop fails even faster:

```bash
python continuity-work/scripts/iterate_s17_reweighting_cuts.py \
  --cell-relaxation build/search/s17-role-corecuts8-lp-role-expanded-rank-cuts24.json \
  --total-cap 16.9995 \
  --iterations 4 \
  --theta-count 120 \
  --center-step 0.03 \
  --sweep-cap 1000 \
  --add-placement-cuts 80 \
  --out build/search/s17-iterative-reweight-payloadcuts-4.json
```

The first iteration has margin `-0.8926459579666615`, sweep worst
`0.556592206046703`, and cell-LP gap `-1.766513589492952`; after adding the
first separator batch, the reweighting LP is infeasible.  A higher-cap control
at `17.2` stays feasible for two separator rounds but still fails on the third,
while the cell-LP gaps remain below `-1.78`.  Thus the current fixed point
support and adaptive cell cover do not sustain the iterative reweighting
program.  The next reweighting attempt would need to add new point support near
the separated holes, not merely adjust weights on the existing support.

Adding support from separated holes helps, but not enough.  The support-growth
variant adds a small rotated grid of candidate points inside each retained
low-coverage placement:

```bash
python continuity-work/scripts/iterate_s17_reweighting_cuts.py \
  --no-weight-payload-cuts \
  --add-support-from-placement-cuts \
  --cell-relaxation build/search/s17-role-corecuts8-lp-role-expanded-rank-cuts24.json \
  --total-cap 16.9995 \
  --iterations 4 \
  --theta-count 120 \
  --center-step 0.03 \
  --sweep-cap 1000 \
  --add-placement-cuts 80 \
  --max-support-cuts 80 \
  --out build/search/s17-iterative-reweight-basecuts-support80-4.json
```

This keeps the base-cut model feasible through `4` iterations, unlike the
fixed-support run, and improves the final separated cell-LP gap to
`-1.4072456595044152`.  But every iteration still finds `1000` low-coverage
placement cuts, and the reweighting margin remains negative after the first
round (`-0.529271`, `-0.557393`, `-0.601781`).  With payload cuts and cap
`16.9995`, moderate support growth still fails after the first separator
batch.  At cap `17.2`, payload-cut support growth stays feasible for `4`
iterations, but the final margin is `-0.9714175580690125`, sweep worst is
`0.6161181379078144`, and the final cell-LP gap is
`-1.8612602850251125`.

So support growth confirms the diagnosis but does not rescue this finite
model.  The separated cell patterns are not merely artifacts of missing point
support in a few holes; the current cell cover/cut family still admits much
lower weighted LP patterns under the reoptimized weights.

## Cut Inventory

The sampled joint cuts break down as:

| kind | count | size range | support range |
| --- | ---: | ---: | ---: |
| `finite_pool_capacity_core` | `61` | `4..6` | `1..6` |
| `finite_pool_role_capacity` | `72` | `27..113` | `3..10` |
| `finite_pool_unextendable_milp_skeleton` | `36` | `11..12` | `-` |
| `local_infeasible_core` | `8` | `3..3` | `-` |
| `local_infeasible_milp_core` | `80` | `3..4` | `-` |
| `local_infeasible_pair_core` | `2` | `2..2` | `-` |
| `local_infeasible_triple_core` | `11` | `3..3` | `-` |
| `sampled_role_local_infeasible_core` | `11` | `7..73` | `2..14` |

The report script also flags joint cuts that are already implied by explicit
pair incompatibilities.  On the final artifact, `12` joint cuts are
edge-redundant: the two `local_infeasible_pair_core` cuts `[39,40]` and
`[377,378]`, plus ten `local_infeasible_triple_core` cuts containing the pair
`[39,40]`.  The two underlying pairs pass a direct padded audit:

```bash
python continuity-work/scripts/audit_s17_pair_incompatibility_subboxes.py \
  build/search/s17-adaptive-cell-refine5-role-corecuts8-extensioncuts.json \
  --pairs '39,40;377,378' \
  --left-subdivisions 2 \
  --right-subdivisions 2 \
  --out build/search/s17-base-pair-core-subbox-audit-2x2.json
```

Both full-cell padded tests already pass; the subdivision audit gives
`128/128` passing subboxes, with worst margin-plus-pad about
`-0.8106593032662214`.  The same run's conservative machine-interval audit,
which directly upper-bounds all four separating-axis margins on each subbox,
also passes `128/128` subboxes, with worst interval axis-margin upper bound
about `-0.88081715405232`.  These cuts therefore belong to the ordinary pair
incompatibility proof burden, not the genuinely joint local-core burden.

The same pair-cover idea does not explain the thinnest remaining local-core
triples.  A bounded diagnostic,

```bash
python continuity-work/scripts/audit_s17_core_pair_cover_subboxes.py \
  build/search/s17-adaptive-cell-refine5-role-corecuts8-extensioncuts.json \
  --cores '16,118,295;16,118,296;237,596,600;16,118,297;237,599,600;9,34,301;102,382,401' \
  --subdivisions 1,2,3 \
  --out build/search/s17-fragile-triple-pair-cover-subboxes.json
```

finds no fully pair-covered fragile triple through subdivision `3`.  At
subdivision `3`, interval-incompatible pairs cover a large but incomplete
fraction of each product: from `16686/19683` for `[9,34,301]` to
`18144/19683` for `[102,382,401]`.  The first fragile core `[16,118,295]`
still leaves `2268` uncovered subbox products, and an ad hoc subdivision-`5`
check of this core still left `34625/1953125` products uncovered.  Thus these
thin triple obligations are not artifacts of a few broad pair boxes; they need
a genuinely joint local certificate or a different aggregate cut.

A more targeted diagnostic identifies the likely joint certificate shape.  For
each fragile core, take the local-polish solution, keep the near-active signed
separating axes, and solve the resulting center-coordinate max-min LP over the
original cell boxes:

```bash
python continuity-work/scripts/audit_s17_core_signed_axis_lp.py \
  build/search/s17-adaptive-cell-refine5-role-corecuts8-extensioncuts.json \
  --cores '16,118,295;237,596,600;102,382,401;9,34,301' \
  --starts 40 \
  --margin-threshold 0.02 \
  --out build/search/s17-fragile-core-signed-axis-lp.json
```

All four representative fragile cores have fixed-axis center-LP optima below
zero.  The max-min signed-margin values are about `-0.0003574` for
`[16,118,295]`, `-0.0006729` for `[237,596,600]`, `-0.0043705` for
`[102,382,401]`, and `-0.0015779` for `[9,34,301]`.  Each case uses exactly
two active signed contacts sharing a square, while the third pair is separated.
This suggests a concrete proof target for the thinnest triples: robustify these
two-contact signed-axis center LPs over the angle boxes, then extract small
Farkas certificates, instead of trying to cover the cores by pair
incompatibilities alone.

The same script now records the active HiGHS dual data.  In each of these four
cores the center-LP optimum has exactly two active signed-contact inequalities
and five active coordinate bounds.  For example, `[16,118,295]` uses contacts
`(16,295,R.v,-)` and `(16,118,R.u,-)` with raw HiGHS marginals about
`-0.6213` and `-0.3787`, and active bounds
`y_16` upper, `x_118` lower, `y_118` lower, `x_295` upper, and `y_295` lower.
The other three cores have the same two-contact/five-bound shape.  This makes
the next certificate step finite and specific: replace the floating axes and
supports by interval-safe bounds, then verify the small dual combination
against the box faces.

The report also turns those duals into explicit weighted-contact upper bounds.
For each active contact family, it normalizes the negative HiGHS marginals to
weights summing to `1`, forms the weighted signed-margin expression, and
maximizes that linear expression over the coordinate box faces.  The resulting
upper bounds match the center-LP optima to roundoff.  For the four
representative cores the base weighted-contact upper bounds are
`-0.0003573669202170393`, `-0.000672916301062837`,
`-0.00437045820000348`, and `-0.0015779001907449963`, respectively.  This is
the concrete finite certificate skeleton: two weighted contacts plus five box
faces.

The signed-axis labels are also stable under sampled angle-box corners.  The
same audit recomputes the fixed labels' axes and supports at all `2^3` angle
corners for each representative triple and resolves the center LP.  All
`4/4` representative triples remain center-infeasible at all corners.  The
worst corner ranges are:

- `[16,118,295]`: `-0.0355756 .. -0.0003574`;
- `[237,596,600]`: `-0.0076031 .. -0.0020616`;
- `[102,382,401]`: `-0.0239705 .. -0.0043705`;
- `[9,34,301]`: `-0.0274663 .. -0.0015779`.

This does not replace interval support bounds, but it strongly suggests that
these four thin cores have stable two-contact signed-axis Farkas certificates
throughout their angle boxes.

The signed-axis audit generalizes to the small local-core obligations in the
top-20 fragile list.  Running

```bash
python continuity-work/scripts/audit_s17_core_signed_axis_lp.py \
  build/search/s17-adaptive-cell-refine5-role-corecuts8-extensioncuts.json \
  --cores '16,118,295;0,102,401,443;16,118,296;237,596,600;16,118,297;237,599,600;9,34,301;237,597,600;237,595,600;102,382,401;268,385,499;17,118,298;102,180,401;102,208,401;237,594,600;103,180,401;118,208,401' \
  --starts 40 \
  --margin-threshold 0.02 \
  --out build/search/s17-top20-small-local-cores-signed-axis-lp.json
```

gives fixed-axis center infeasibility for `17/17` small cores, and all `17/17`
remain center-infeasible at all sampled angle-box corners.  The base max-min
margin range is `[-0.008293424001495337, -0.0003573669202170832]`, and the
angle-corner worst-margin range is
`[-0.00946837962087226, -0.0003573669202170832]`.  Sixteen of these are
size-`3` cores with the same two-contact/five-bound certificate shape; the
remaining size-`4` core `[0,102,401,443]` has a three-contact/six-bound
certificate.  This turns the top small local-core proof burden into a finite
family of signed-axis weighted-contact certificates rather than unrelated
local optimizer artifacts.

The same audit now runs directly from the local-core cuts in the final
adaptive-cell artifact:

```bash
python continuity-work/scripts/audit_s17_core_signed_axis_lp.py \
  build/search/s17-adaptive-cell-refine5-role-corecuts8-extensioncuts.json \
  --cores-from-cuts \
  --max-core-size 4 \
  --starts 40 \
  --margin-threshold 0.02 \
  --out build/search/s17-all-small-local-cores-signed-axis-lp.json
```

This loads `99` unique local cores of size at most `4`: `8`
`local_infeasible_core` triples, `79` `local_infeasible_milp_core` triples,
one `local_infeasible_milp_core` quadruple, and `11`
`local_infeasible_triple_core` triples.  All `99/99` have negative fixed-axis
center LP optima, and all `99/99` remain center-infeasible at every angle-box
corner.  The base max-min margin range is
`[-0.8838023534734543, -0.0003573669202170832]`; the angle-corner worst-margin
range is `[-0.8915943283174037, -0.0003573669202170832]`.  By certificate
shape, `88` size-`3` cores use the two-contact/five-bound pattern, `9`
size-`3` cores use a one-contact/six-bound pattern, `1` size-`3` core has
three near contacts but a one-contact/six-bound active certificate, and the
single size-`4` core uses the three-contact/six-bound pattern.  Thus every
small local-core cut currently used by the final sampled obstruction has a
compact signed-axis Farkas target; the remaining proof work is to intervalize
these weighted-contact certificates over their angle and center boxes.

The first angle-box optimization pass shows why the certificate weights should
also be part of the proof object.  Reusing the fixed center-LP dual weights and
optimizing the resulting weighted signed-margin bound over the whole angle box
works for `97/99` small cores, but fails for the two weakest triples:
`[16,118,295]` has optimized upper bound `+0.0002717720090812392`, and
`[16,118,296]` has optimized upper bound `+0.0000859538598421139`.  A small
sampled LP over the same active contacts fixes this by choosing contact
weights against the center/corner angle samples and then optimizing the chosen
weighted certificate over the continuous angle box:

```bash
python continuity-work/scripts/audit_s17_core_signed_axis_lp.py \
  build/search/s17-adaptive-cell-refine5-role-corecuts8-extensioncuts.json \
  --cores-from-cuts \
  --max-core-size 4 \
  --starts 40 \
  --margin-threshold 0.02 \
  --angle-opt-starts 16 \
  --reweight-angle-samples 16 \
  --reweight-angle-opt-starts 48 \
  --out build/search/s17-all-small-local-cores-reweighted-angle-box-cert.json
```

In that run the reweighted certificate is negative for `99/99` small cores.
The optimized upper-bound range is
`[-0.8838023559206629, -0.0002834389184771524]`; the weakest case remains
`[16,118,295]`.  The two-contact weights for the weakest triple are about
`0.623877` on `(16,295,R.v,-)` and `0.376123` on `(16,118,R.u,-)`, giving
continuous optimized bound `-0.0002834389184771524`.  This is still an
optimization diagnostic rather than an interval proof, but it identifies the
right finite certificate data: active signed contacts plus locally reweighted
nonnegative coefficients, not necessarily the raw center-LP dual vector.

The reweighted certificates also pass a conservative interval-subdivision
diagnostic.  For a fixed set of contact weights, the verifier bounds the
weighted signed-margin expression over an angle subbox by using nominal center
deltas and the small center-offset radii, lower-bounding the trigonometric
support term and upper-bounding the center coefficients.  Running

```bash
python continuity-work/scripts/audit_s17_core_signed_axis_lp.py \
  build/search/s17-adaptive-cell-refine5-role-corecuts8-extensioncuts.json \
  --cores-from-cuts \
  --max-core-size 4 \
  --starts 10 \
  --margin-threshold 0.02 \
  --reweight-angle-samples 8 \
  --reweight-angle-opt-starts 8 \
  --interval-depth 34 \
  --out build/search/s17-all-small-local-cores-interval-depth34.json
```

certifies all `99/99` small local cores by subdivision of their angle boxes.
The terminal interval upper-bound range is
`[-0.8780257087686214, -7.492809702689006e-09]`.  The tightest certified case
is the quadruple `[0,102,401,443]`, which needs `8375` certified terminal
boxes; the weakest triple `[16,118,295]` certifies with terminal upper bound
`-6.675853400262779e-08` over `5510` terminal boxes.  This is still a
floating-point interval diagnostic rather than a machine-checkable certificate,
but it removes the main numerical gap between the signed-axis LP obstruction
and a finite interval certificate format for all small local-core cuts.

## Fragile Certification Targets

The smallest sampled capacity slack is `1`.  The first certification targets
are therefore the capacity cuts whose sampled extension upper bound is only
one below the needed count:

- `finite_pool_capacity_core` at positions `70` and `87`, each with support
  `1`, needing `13` extensions and having sampled upper bound `12`.
- `finite_pool_capacity_core` at positions `41` and `42`, each with support
  `6`, needing `13` extensions and having sampled upper bound `12`.
- `finite_pool_role_capacity` at positions `254`, `214`, and `222`, with
  supports `6`, `10`, and `10`, each with sampled slack `1`.

The exact and stronger-coloring audits above remove the earliest support-`6`
four-cell `[104,...]` capacity cuts, the broad role-capacity cuts, and the
named support-`1` cell-index cuts from the truly fragile list: their greedy
bounds were conservative.  The sampled completion-capacity side now looks less
fragile than the thin local-core side, though it still needs uniform
interval-certified replacements rather than finite-pool coloring evidence.

A later source-aware audit removes the remaining slack-`1` interpretation from
the whole final cut list.  The capacity audit can now load every
`finite_pool_capacity_core` cut from the final artifact and follow each cut
back to the skeleton artifact that supplied its representative occurrences:

```bash
python continuity-work/scripts/audit_s17_capacity_core_coloring.py \
  build/search/s17-adaptive-cell-refine5-role-corecuts8-extensioncuts.json \
  --from-cuts \
  --out build/search/s17-all-capacity-core-coloring-audit.json
```

This checks all `61` finite-pool capacity cores over `166` source occurrences.
The strengthened best-slack distribution by minimum occurrence slack is
`{3: 2, 4: 5, 5: 21, 6: 24, 7: 8, 8: 1}`.  The two weakest capacity cores are
`[104,301,401,600]` and `[301,401,569,600]`, each with strengthened slack
range `[3,4]`.

The role-capacity audit also needs source-aware role definitions, because role
numbers are local to the mining pass that created the cut.  Running

```bash
python continuity-work/scripts/audit_s17_role_capacity_coloring.py \
  build/search/s17-adaptive-cell-refine5-role-corecuts8-extensioncuts.json \
  --from-cuts \
  --definition-artifact build/search/s17-adaptive-cell-refine5-role-capacity-extensioncuts.json \
  --definition-artifact build/search/s17-adaptive-cell-refine5-role-corecuts6-extensioncuts.json \
  --definition-artifact build/search/s17-adaptive-cell-refine5-role-corecuts7-extensioncuts.json \
  --out build/search/s17-all-role-capacity-coloring-audit.json
```

checks all `72` final role-capacity cuts over `488` source occurrences.  The
strengthened best-slack distribution is
`{3: 1, 4: 5, 5: 8, 6: 19, 7: 21, 8: 8, 9: 10}`.  The weakest role-capacity
cut is final position `214`, with roles `[8,9,10,11]` in the
`role-corecuts7` role system and strengthened slack range `[3,4]`.  Thus the
completion-capacity layer is not currently the numerically fragile part of the
sampled obstruction; its remaining gap is proof format, not slack.

A cut-family sensitivity audit separates numerical fragility from structural
importance:

```bash
python continuity-work/scripts/report_s17_cut_family_sensitivity.py \
  build/search/s17-adaptive-cell-refine5-role-corecuts8-extensioncuts.json \
  --outside-floor 1.267 \
  --milp-time-limit 20 \
  --out build/search/s17-cut-family-sensitivity-floor1p267.json
```

At outside floor `1.267`, the baseline MILP gap is
`+0.009259295400958933`.  Dropping all capacity cuts loses the obstruction
with gap `-0.31886037067461714`, and dropping only
`finite_pool_role_capacity` cuts gives gap `-0.3182734139949801`; role
capacity is therefore structurally essential even though its strengthened
finite-pool slack is not thin.  Dropping all local-core cuts gives gap
`-0.27560615121914367`.  Within local cores, the critical family is
`sampled_role_local_infeasible_core`: dropping only those `11` cuts gives gap
`-0.07774893585695608`, whereas dropping the `80`
`local_infeasible_milp_core` cuts or the `8` `local_infeasible_core` cuts
leaves the same positive gap as baseline.  The stored `core_indices` examples
inside the sampled-role local cuts are duplicates of the `99` already
interval-certified small cores, so their remaining proof burden is not local
infeasibility; it is the uniform reduction from each role tuple to one of
those small certified cores.

An exact-triple coverage audit quantifies that remaining role-local gap:

```bash
python continuity-work/scripts/report_s17_role_local_core_coverage.py \
  build/search/s17-adaptive-cell-refine5-role-corecuts8-extensioncuts.json \
  --definition-artifact build/search/s17-adaptive-cell-refine5-role-capacity-secondpass-extensioncuts2.json \
  --definition-artifact build/search/s17-adaptive-cell-refine5-role-corecuts-extensioncuts.json \
  --definition-artifact build/search/s17-adaptive-cell-refine5-role-corecuts2-extensioncuts.json \
  --definition-artifact build/search/s17-adaptive-cell-refine5-role-corecuts3-extensioncuts.json \
  --definition-artifact build/search/s17-adaptive-cell-refine5-role-corecuts4-extensioncuts.json \
  --definition-artifact build/search/s17-adaptive-cell-refine5-role-corecuts5-extensioncuts.json \
  --definition-artifact build/search/s17-adaptive-cell-refine5-role-capacity-thirdpass-extensioncuts.json \
  --definition-artifact build/search/s17-adaptive-cell-refine5-role-capacity-fourthpass-extensioncuts.json \
  --certified-cores build/search/s17-all-local-core-examples-interval-depth34.json \
  --out build/search/s17-role-local-core-coverage.json
```

Across the `11` sampled role-local cuts, there are `20671` triples with one
cell from each role.  Existing pair incompatibilities or exact certified cores
cover `9009`, leaving `11662` uncovered.  The largest gaps are final position
`280` (`7599` uncovered of `11136` triples), position `236` (`2025` uncovered
of `3072`), and position `195` (`1720` uncovered of `2200`).  A first exact
certificate batch for `20` uncovered triples all certifies at interval depth
`20`, with terminal upper-bound range
`[-0.0037849014434692832, -0.00004552564664652144]`, but adding those
certificates only reduces the uncovered count to `11642`.  Thus brute-force
exact triple enumeration is the wrong proof object for this layer; what is
needed is a role-box signed-contact certificate or another uniform argument
covering whole role products at once.

A first role-box signed-axis probe tests that uniform alternative directly:

```bash
python continuity-work/scripts/probe_s17_role_box_signed_axis.py \
  build/search/s17-adaptive-cell-refine5-role-corecuts8-extensioncuts.json \
  --definition-artifact build/search/s17-adaptive-cell-refine5-role-capacity-secondpass-extensioncuts2.json \
  --definition-artifact build/search/s17-adaptive-cell-refine5-role-corecuts-extensioncuts.json \
  --definition-artifact build/search/s17-adaptive-cell-refine5-role-corecuts2-extensioncuts.json \
  --definition-artifact build/search/s17-adaptive-cell-refine5-role-corecuts3-extensioncuts.json \
  --definition-artifact build/search/s17-adaptive-cell-refine5-role-corecuts4-extensioncuts.json \
  --definition-artifact build/search/s17-adaptive-cell-refine5-role-corecuts5-extensioncuts.json \
  --definition-artifact build/search/s17-adaptive-cell-refine5-role-capacity-thirdpass-extensioncuts.json \
  --definition-artifact build/search/s17-adaptive-cell-refine5-role-capacity-fourthpass-extensioncuts.json \
  --positions 280,236,195 \
  --sample-limit 4 \
  --starts 20 \
  --margin-threshold 0.02 \
  --reweight-angle-samples 8 \
  --reweight-angle-opt-starts 8 \
  --out build/search/s17-role-box-signed-axis-largest3.json
```

Here each sampled exact core keeps its signed-contact chart, but each sampled
cell is replaced by a coarse box covering the whole corresponding role
cluster.  For the three largest uncovered role-local cuts this certifies
`0/3`; the best center-LP margins remain positive:

- position `195`: `0.06699..0.06714`;
- position `236`: `0.04081..0.04984`;
- position `280`: `0.04311..0.17940`.

Geometric subrole subdivision makes the obstruction visible but still does not
close it.  With `4` subclusters per role, position `236` has `36/64`
subrole products fixed-axis center-infeasible and `32/64` with negative
reweighted angle-box certificates
(`build/search/s17-role-box-signed-axis-pos236-sub4.json`).  The analogous
center-only `4`-subcluster probes certify `30/64` products for position `195`
and `28/64` for position `280`
(`build/search/s17-role-box-signed-axis-pos195-280-sub4-center.json`).  Finer
center-only subdivision of position `236` improves but does not converge to a
complete pointwise local proof: `358/512` products at `8` subclusters per role
and `1091/1536` products at `16` subclusters per role are center-infeasible.

The residual is not merely an interval-width artifact.  Three worst positive
representatives from the position-`236` `16`-subcluster run,
`[13,35,296]`, `[28,33,294]`, and `[13,34,298]`, remain locally positive in
the exact-cell signed-axis audit with `80` starts: fixed-axis margins
`0.01005`, `0.01963`, and `0.01144`, and reweighted angle-box upper bounds
`0.01170`, `0.01973`, and `0.01185`
(`build/search/s17-role-box-pos236-positive-representatives-exact-shallow.json`).
So the role-local layer cannot be reduced to "every role triple is locally
infeasible" with this certificate family.  The remaining proof object has to
use either a stronger completion/capacity argument for the positive residual
products, or a different continuum chart whose variables include more of the
17-square context than the three selected role cells.

The smallest local margins are also thin.  The closest sampled local-core
failures are:

- `local_infeasible_milp_core` position `101`, indices `[16,118,295]`,
  margin `-0.0004195123067711193`;
- `local_infeasible_milp_core` position `246`, indices `[0,102,401,443]`,
  margin `-0.0005706657197436238`;
- `local_infeasible_milp_core` position `100`, indices `[16,118,296]`,
  margin `-0.0005968356704076916`;
- `local_infeasible_milp_core` position `232`, indices `[237,596,600]`,
  margin `-0.0007277899508617569`;
- `sampled_role_local_infeasible_core` position `279`, the role cut supported
  by cores `[237,599,600]`, `[237,597,600]`, `[237,595,600]`,
  `[237,594,600]`, `[237,592,600]`, and `[237,593,600]`; its closest sampled
  margin is `-0.000825737395036219`.

## Outside-Floor Cover Gap

The outside-floor cover remains a separate obstruction from the cell LP.  A
full sampled gap report can be generated with:

```bash
python continuity-work/scripts/report_s17_outside_floor_cover_gap.py \
  build/search/s17-adaptive-low-coverage-cell-probe-refine5-floor1p267.json \
  --outside-floor 1.267 \
  --choice near-loss \
  --max-loss 0.08 \
  --cluster-radius 0.12 \
  --xy-radii 0.00025,0.0005,0.001,0.002,0.005,0.01,0.02 \
  --theta-radii 0.00025,0.0005,0.001,0.002,0.005,0.01,0.02 \
  --keep-clusters 40 \
  --out build/search/s17-outside-floor-cover-gap-refine5-smallradii.json
```

At outside floor `1.267`, the refine5 near-loss cell family covers only `630`
of the `1724` sampled pool placements with weighted coverage at most `1.267`;
`1094` remain uncovered, grouped into `158` greedy clusters at radius `0.12`.
The lowest uncovered cluster has coverage `0.9283919579510735`, and the first
five subunit clusters have representatives near
`(1.204,1.483,0.841)`, `(3.235,1.330,0.795)`,
`(2.320,2.061,0.723)`, `(1.462,2.515,1.522)`, and
`(1.484,2.598,1.116)`.

Restricting to placements with coverage at most `1.0` leaves `42` uncovered
samples in `13` clusters.  With the smaller radius grid above, each of the
first five subunit representatives admits a no-loss or near-loss robust cell,
but only at radii around `0.00025..0.001`, and each such candidate covers only
one sampled uncovered placement.  This suggests that the next outside-floor
attempt should not simply add a few broad adaptive boxes.  It needs either a
structural continuum cover for these subunit holes or a new point-support
weighting that removes them as low-coverage placements.

A finite point-support patch LP tests the latter possibility on the sampled
representatives:

```bash
python continuity-work/scripts/lp_s17_uncovered_patch_points.py \
  build/search/s17-outside-floor-cover-gap-refine5-smallradii.json \
  --max-coverage 1.0 \
  --max-clusters 40 \
  --outside-floor 1.267 \
  --out build/search/s17-uncovered-subunit-patch-lp.json
```

This keeps the existing unavoidable cut-pool constraints, adds candidate
support points inside the uncovered representative squares, and minimizes the
total reweighted point mass.  For the `13` subunit representatives, forcing
coverage up to `1.267` already needs total weight `17.113840898501138`, above
the obstruction threshold.  Forcing the same representatives only to coverage
`1.0` is feasible at total weight `16.860563345017532`.  Extending the
`1.267` target to the first `40` uncovered clusters raises the finite LP total
to `17.70731304115565`.  Thus the sampled data argues against a cheap
point-support patch of the current weights; reaching outside floor `1.267`
would require a more global redesign of the weight system or a lower required
outside floor from stronger cell-side cuts.

The cell-side floor sensitivity quantifies the second alternative:

```bash
python continuity-work/scripts/report_s17_cell_floor_sensitivity.py \
  build/search/s17-adaptive-cell-refine5-role-corecuts8-extensioncuts.json \
  --outside-floors 0.9,1.0,1.05,1.1,1.15,1.2,1.25,1.267,1.3,1.337,1.4 \
  --milp-time-limit 20 \
  --out build/search/s17-cell-floor-sensitivity-final.json
```

For the current cell costs and final sampled joint cuts, the integer cell model
first beats the weighted total at sampled floor `1.267`, with gap about
`0.00926` and outside mass `5`.  The LP relaxation does not beat the weighted
total until roughly floor `1.33`; at floor `1.267` its gap is still
`-0.27850` with outside mass `5`.  At floor `1.0`, both LP and MILP choose
outside mass `10` and sit about `1.77152` below the weighted total.  Therefore
the finite evidence rules out a small adjustment story in either direction:
patching the subunit holes up to `1.267` costs too much point mass, while
lowering the outside floor toward `1.0` would require a qualitatively stronger
cell-side obstruction that removes many outside placements.

Naively adding the uncovered representatives as explicit cells confirms that
cover refinement must be coupled to new joint cuts:

```bash
python continuity-work/scripts/augment_s17_cells_from_cover_gap.py \
  build/search/s17-adaptive-cell-refine5-role-corecuts8-extensioncuts.json \
  build/search/s17-outside-floor-cover-gap-refine5-smallradii.json \
  --max-coverage 1.0 \
  --max-clusters 40 \
  --out build/search/s17-adaptive-cell-refine5-plus-subunit-covergap.json
```

Adding the `13` subunit representative cells raises the cell count from `611`
to `624` and adds `1722` pair incompatibilities involving the new cells, but
weakens the final sampled obstruction: at floor `1.267` the integer gap moves
from `+0.00926` to `-0.16093`, and the first sampled integer crossing shifts
to about `1.3`.  Adding candidate cells for the first `40` uncovered clusters
is worse: with `651` cells, both LP and MILP remain below the weighted total
even at outside floor `1.5`, with gap about `-0.84189`, because the model uses
the new cover-gap cells as low-cost placements.  Thus the next refinement
cannot merely add cells for uncovered holes; it must also mine or prove the
role-completion/local-stress constraints that prevent many such holes from
coexisting in a 17-packing.

The first augmented joint-cut repair attempt is also negative for the subunit
case:

```bash
python continuity-work/scripts/separate_s17_lp_local_core_cuts.py \
  build/search/s17-adaptive-cell-refine5-plus-subunit-covergap.json \
  --outside-floor 1.267 \
  --min-core-size 3 \
  --max-core-size 6 \
  --max-candidates-per-size 160 \
  --max-checks-per-iteration 160 \
  --max-cuts-per-iteration 8 \
  --max-iterations 8 \
  --starts 12 \
  --out build/search/s17-plus-subunit-local-core-cuts.json
```

This checks `160` of `198` mass-violating local-core candidates and finds
`0` cuts; the LP gap remains `-0.3951855301417275`.  On the broader
`40`-cluster augmentation, the same separator mines `30` local-core cuts, but
still stalls at gap `-0.9271798547051553`.  Thus small local-core cuts do not
repair the augmented cover-gap model.  The needed joint information is more
global: completion capacity, role-level exclusions, or a stress/reduction
argument tying these holes to the known near-miss chart.

The integer side tells the same story.  Running the MILP skeleton cutter on
the subunit augmentation,

```bash
python continuity-work/scripts/cut_s17_cell_milp_skeletons.py \
  build/search/s17-adaptive-cell-refine5-plus-subunit-covergap.json \
  --outside-floor 1.267 \
  --max-iterations 8 \
  --starts 8 \
  --max-core-size 6 \
  --time-limit 20 \
  --cut-unextendable \
  --out build/search/s17-plus-subunit-milp-skeleton-cuts.json
```

mines `8` local-infeasible MILP core cuts but still reaches the iteration
limit with gap `-0.14520357255134186`.  Several mined cores involve the new
cover-gap cells, such as `[118,401,623]`, `[401,618]`, `[104,401,623]`, and
`[606,614]`.  This confirms that cover-gap refinement creates real new
integer skeletons to certify, not just a fractional artifact.

Role-level abstraction of these new cores is weak in the current sample:

```bash
python continuity-work/scripts/mine_s17_role_core_cuts.py \
  build/search/s17-plus-subunit-milp-skeleton-cuts.json \
  --cluster-radius 0.16 \
  --min-core-size 2 \
  --max-core-size 5 \
  --min-support 2 \
  --max-cuts 20 \
  --out build/search/s17-plus-subunit-role-core-cuts.json
```

This finds only one repeated role-core cut, supported by cores
`[118,401,623]` and `[104,401,623]`, expanding to `35` cell indices including
cover-gap cells `618` and `623`.  Adding it improves the target-floor MILP gap
only from `-0.16093357757684856` to `-0.141725022264044`, with the first
sampled integer crossing still around floor `1.3`.  Radii `0.08` and `0.24`
also produce only one repeated role-core candidate.  The augmented-cover
repair therefore needs a richer source of repeated structure than the first
eight mined MILP cores provide.

The cover-gap cells are nevertheless not a separate appendage family.  Mapping
the representatives to the dominant near-miss anchor,

```bash
python continuity-work/scripts/report_s17_covergap_anchor_roles.py \
  build/search/s17-outside-floor-cover-gap-refine5-smallradii.json \
  --max-coverage 1.0 \
  --max-clusters 40 \
  --out build/search/s17-covergap-anchor-roles-subunit.json
```

classifies all `13` subunit representatives as nearest to core anchor roles,
not appendage roles.  The first five subunit holes map to tilted core roles
`9`, `15`, `11`, `10`, and `10`; the remaining coverage-`1.0` holes mostly
map to the left vertical core roles `0` and `1`.  Extending to the first `40`
uncovered clusters below floor `1.267` again gives `40/40` core-role
classifications across `12` core roles.  Thus the cover-gap problem appears to
be a thickened/fragmented version of the core-chart reduction problem, not an
independent appendage-completion problem.  A useful next structural cut should
therefore relate these nearby core-role cells to the signed stress chart, or
show that the off-chart core-role perturbations are movable.

The direct chart-perturbation diagnostic tests this relation by replacing the
nearest anchor core square with each cover-gap representative and then checking
the signed pair rows used by the exact stress certificate:

```bash
python continuity-work/scripts/report_s17_covergap_chart_perturbations.py \
  build/search/s17-outside-floor-cover-gap-refine5-smallradii.json \
  --max-coverage 1.0 \
  --max-clusters 40 \
  --out build/search/s17-covergap-chart-perturbations-subunit.json

python continuity-work/scripts/report_s17_covergap_chart_perturbations.py \
  build/search/s17-outside-floor-cover-gap-refine5-smallradii.json \
  --max-coverage 1.267 \
  --max-clusters 40 \
  --out build/search/s17-covergap-chart-perturbations-top40.json
```

For the `13` subunit representatives, `12/13` substituted cores satisfy all
tested pair-row chart assumptions.  The sole failure is the role-`15` subunit
hole at cluster `1`, and it fails only the selected-axis condition for
certificate pair row `6`; the expected projection sign remains positive, with
minimum signed projection `0.7570718481909374` and axis gap
`0.08342473288990304`.  For the first `40` representatives below floor
`1.267`, `38/40` pass.  The second failure is a role-`13` coverage-`1.0`
representative failing selected-axis row `3`; the worst top-40 signed
projection is still positive at `0.45672994987845145`, while the worst axis
gap is `0.38818993960710424`.  Thus the immediate obstruction is narrower
than arbitrary off-chart behavior: the cover-gap representatives largely
remain in the certificate's sign chamber, and the exceptions are axis-choice
flips.  A plausible next stress-side move is to generate companion certificates
for the few adjacent axis charts rather than treat the cover-gap cells as a
new global family.

A first sampled stress-LP check shows that the companion certificates cannot
be obtained by merely changing the flipped row while keeping the same
13-row support:

```bash
python continuity-work/scripts/probe_s17_adjacent_axis_stress_lp.py \
  build/search/s17-covergap-chart-perturbations-top40.json \
  --t-count 21 \
  --out build/search/s17-adjacent-axis-stress-lp-top40-t21.json
```

The diagnostic replaces row `6` by the adjacent label
`(12,14,L.v,-1)` for the role-`15` subunit failure, and row `3` by
`(4,12,L.v,+1)` for the role-`13` top-40 failure.  The base chart has a
negative sampled stress at all `21/21` tested `t` values, with objective range
`[-0.06666666666666661, -0.014141414141414255]`.  Each one-row adjacent chart,
and the combined adjacent chart, is feasible at only `1/21` samples: the
degenerate endpoint `t=0`.  Thus the adjacent-axis route remains plausible,
but it needs new stress support rows, not just a relabeling of the existing
certificate support.

Allowing new support rows gives a positive sampled target.  The broader
diagnostic builds, for each adjacent cover-gap representative, the local row
pool consisting of every best selected-axis row for every core pair, together
with all boundary rows:

```bash
python continuity-work/scripts/mine_s17_adjacent_stress_support.py \
  build/search/s17-covergap-chart-perturbations-top40.json \
  --axis-gap 0.0 \
  --t-count 51 \
  --out build/search/s17-adjacent-stress-support-bestaxis-top40-t51.json
```

For both adjacent failures this `213`-label row pool has feasible negative
sampled stresses at all `51/51` tested `t` values.  The role-`15` subunit
failure has objective range
`[-0.20000000000000023, -0.014786496147614098]` and a support union of `31`
labels across the sampled LP optima.  The role-`13` top-40 failure has
objective range `[-0.20000000000000023, -0.014141414141414295]` and a support
union of `33` labels.  Replacing all boundary rows by nearest-boundary rows
still works for the role-`15` failure but not for the role-`13` failure
(`11/21` negative samples), so at least one adjacent chart appears to need
non-nearest boundary inequalities in the stress support.  The next exact
stress-mining target should therefore be a small stable subset extracted from
these recurring sampled supports, not the original certificate support.

The recurring sampled supports reduce to small stable targets:

```bash
python continuity-work/scripts/reduce_s17_adjacent_stress_support.py \
  build/search/s17-adjacent-stress-support-bestaxis-top40-t51.json \
  --test-t-count 201 \
  --out build/search/s17-adjacent-stress-support-reduced-top40-t201.json
```

For the role-`15` failure, the first working recurring-support prefix has `14`
labels and remains unchanged by greedy deletion.  It is negative at all
`201/201` test samples, with objective range
`[-0.20000000000000018, -0.004127025451499566]`.  For the role-`13` failure,
the first working prefix has `12` labels, also unchanged by greedy deletion,
and is negative at all `201/201` samples with objective range
`[-0.06676464316035371, -0.014136219391958207]`.  These two small row sets are
the most concrete adjacent-chart certificate targets currently available:
they are small enough for exact rational interpolation, but distinct enough
from the original 13-row certificate to explain why same-support relabeling
failed.

An exact rational-sample audit separates the two reduced targets:

```bash
python continuity-work/scripts/audit_s17_reduced_stress_exact_samples.py \
  build/search/s17-adjacent-stress-support-reduced-top40-t201.json \
  --t-count 21 \
  --out build/search/s17-adjacent-reduced-stress-exact-samples-t21.json
```

For the role-`13` reduced support, all `21/21` rational samples have a unique
exact stress solution, full rank `12`, and negative objective; `19/21` samples
are strictly positive, with only the endpoints losing strict positivity.  At
the coarser `11`-sample grid the independent row pattern is stable throughout
the interior, and the objective ranges from `-0.06666666666666667` at the
endpoints to `-0.014141414141414142` near `t=1/2`.  This is a strong candidate
for direct rational-function interpolation.

For the role-`15` reduced support, all rational samples are consistent but have
rank `13` on `14` labels.  The same `13` independent rows persist throughout
the interior, so this target has a stable one-parameter stress family rather
than a unique sampled stress.  It still matches the numerical LP evidence, but
exact synthesis will need either a gauge choice for the free parameter or a
piecewise/basis-selected sub-support before polynomial sign checks.

The role-`13` target now has an exact synthesized certificate:

```bash
python continuity-work/scripts/synthesize_s17_reduced_stress_certificate.py \
  build/search/s17-adjacent-stress-support-reduced-top40-t201.json \
  --cluster 20 \
  --rows sum,x3,x5,x11,x7,x6,y5,x9,x10,x14,y6,y9 \
  --out continuity-work/certificates/s17-4p6-role13-adjacent-stress.json

python continuity-work/scripts/verify_s17_core_stress_certificate.py \
  continuity-work/certificates/s17-4p6-role13-adjacent-stress.json \
  --out build/search/s17-role13-adjacent-stress-verify.json
```

The verifier returns `ok=True` on the `12`-row certificate.  The synthesized
weights have numerator degrees `2..4` and denominator degrees `2..4`; all
support coefficient sign checks pass, the stress weights sum to one, all `30`
center-coordinate coefficients cancel, and the objective numerator is certified
negative on `32` Bernstein subintervals.  This proves the selected adjacent
role-`13` signed chart, conditional on the same structured-core orientation
model used by the original core-stress verifier.  The remaining adjacent
stress target from the current cover-gap audit is the role-`15` one-parameter
support.

Trying to resolve the role-`15` free parameter by simply deleting one support
row does not produce a useful exact certificate.  The synthesizer can now omit
individual labels via `--drop-label-indices`; using the stable independent row
set
`sum,x2,x8,x10,y2,x4,x12,y3,y4,x5,x11,x3,y5`, all `14` one-row deletions were
tested in scratch under `build/search/role15-drop-synthesis/`.  Drops `0..3`
verify the algebraic identities but fail support/objective sign checks.  Drops
`9..13` have nonnegative support coefficients but the objective numerator is
not certified negative.  Drops `4..8` generate very large rational payloads
(`2.7MB` to `14MB` for a single synthesized candidate) and are not promising
small certificate targets; the large-coefficient verifier run timed out before
finishing drop `4`.  Thus the role-`15` chart probably needs a genuine gauge
choice inside the one-parameter stress family, or a different reduced support,
rather than a naive 13-label deletion.

The numerical LP basis pattern is much more structured than the failed
one-row deletion suggests:

```bash
python continuity-work/scripts/analyze_s17_reduced_stress_basis_patterns.py \
  build/search/s17-adjacent-stress-support-reduced-top40-t201.json \
  --cluster 1 \
  --t-count 401 \
  --out build/search/s17-role15-reduced-stress-basis-patterns-t401.json
```

On this dense grid the role-`15` support has `401/401` feasible negative
samples but only four support patterns.  The endpoints use two degenerate
7-label supports.  The interior is split between two 9-label bases: labels
`[0,1,2,3,9,10,11,12,13]` on `0.0025 <= t <= 0.4125`, and labels
`[0,1,2,3,4,5,6,7,8]` on `0.415 <= t <= 0.9975`.  The first interior basis
uses the `3-5-11` and `10-11` chain rows, while the second uses the `3-4-12`
and `10-12` chain rows; both share the initial `2-8-10` block and square-`2`
boundary rows.  Thus the likely role-`15` exact route is not a global 13-row
sub-support but a two-chart, two-basis certificate with a switch near
`t ~= 0.414`.

The two-basis role-`15` route now has exact interval certificates with a
rational switch at `t = 2/5`:

```bash
python continuity-work/scripts/synthesize_s17_reduced_stress_certificate.py \
  build/search/s17-adjacent-stress-support-reduced-top40-t201.json \
  --cluster 1 \
  --drop-label-indices 4,5,6,7,8 \
  --rows sum,x2,x8,x10,y2,x3,x5,x11,y5 \
  --interval 0,2/5 \
  --out continuity-work/certificates/s17-4p6-role15-adjacent-low-stress.json

python continuity-work/scripts/synthesize_s17_reduced_stress_certificate.py \
  build/search/s17-adjacent-stress-support-reduced-top40-t201.json \
  --cluster 1 \
  --drop-label-indices 9,10,11,12,13 \
  --rows sum,x2,x8,x10,y2,x4,x12,y3,y4 \
  --interval 2/5,1 \
  --out continuity-work/certificates/s17-4p6-role15-adjacent-high-stress.json
```

Both certificates verify with
`continuity-work/scripts/verify_s17_core_stress_certificate.py`.  The low
certificate has `9` support rows on interval `[0,2/5]`; the high certificate
has `9` support rows on `[2/5,1]`.  In each case the verifier reports
`ok=True`: support coefficient signs, sum-to-one, all `30` coordinate
cancellations, objective identity, and objective negativity all pass on the
stated interval.  Together with the original core-stress certificate and the
role-`13` adjacent certificate, the currently observed cover-gap adjacent
stress-chart targets are now exact; the remaining obstruction is the uniform
reduction from weighted-cell survivors into these signed charts.

The sampled cover-gap representatives are covered by these exact signed
charts when tested directly against all four certificates:

```bash
python continuity-work/scripts/report_s17_covergap_stress_chart_cover.py \
  build/search/s17-outside-floor-cover-gap-refine5-smallradii.json \
  --max-coverage 1.0 \
  --max-clusters 40 \
  --out build/search/s17-covergap-stress-chart-cover-subunit.json

python continuity-work/scripts/report_s17_covergap_stress_chart_cover.py \
  build/search/s17-outside-floor-cover-gap-refine5-smallradii.json \
  --max-coverage 1.267 \
  --max-clusters 40 \
  --out build/search/s17-covergap-stress-chart-cover-top40.json

python continuity-work/scripts/report_s17_covergap_stress_chart_cover.py \
  build/search/s17-outside-floor-cover-gap-refine5-smallradii.json \
  --row-source cluster-members \
  --max-coverage 1.0 \
  --max-clusters 40 \
  --out build/search/s17-covergap-stress-chart-cover-subunit-members.json

python continuity-work/scripts/report_s17_covergap_stress_chart_cover.py \
  build/search/s17-outside-floor-cover-gap-refine5-smallradii.json \
  --row-source cluster-members \
  --max-coverage 1.267 \
  --max-clusters 40 \
  --out build/search/s17-covergap-stress-chart-cover-top40-members.json

python continuity-work/scripts/report_s17_covergap_stress_chart_cover.py \
  build/search/s17-outside-floor-cover-gap-refine5-smallradii.json \
  --row-source candidate-cell-corners \
  --max-coverage 1.0 \
  --max-clusters 40 \
  --out build/search/s17-covergap-stress-chart-cover-subunit-cell-corners.json

python continuity-work/scripts/report_s17_covergap_stress_chart_cover.py \
  build/search/s17-outside-floor-cover-gap-refine5-smallradii.json \
  --row-source candidate-cell-corners \
  --max-coverage 1.267 \
  --max-clusters 40 \
  --out build/search/s17-covergap-stress-chart-cover-top40-cell-corners.json
```

The subunit run has `13` tested representatives and `13` pair-chart-covered
representatives.  The top-40 floor run has `40` tested representatives and
`40` pair-chart-covered representatives.  Recomputing the uncovered pool and
testing every sampled member in the first reported clusters strengthens this:
the subunit member run has `42` tested rows and `42` pair-chart-covered rows,
while the top-40 member run has `517` tested rows and `517`
pair-chart-covered rows.  Testing all corners of the proposed representative
candidate cells gives the same signal: `104/104` subunit cell corners and
`320/320` top-40 cell corners are pair-chart-covered.  This is still a corner
diagnostic rather than an interval proof over the candidate boxes, but it
suggests the proposed cover-gap boxes are not immediately crossing the known
stress-chart walls.  The high role-`15` interval certificate applies rather
than the low one on these sampled rows, because the structured tilted
parameter is `t ~= 0.470679 > 2/5`.  The reports record
`full_margin_covered_count = 0`, which is expected for isolated cover-gap
placements: they are not complete valid packings, so their boundary and
selected-pair margins are diagnostics rather than direct stress-certificate
hypotheses.  The important sampled conclusion is that the known low-coverage
holes no longer require additional adjacent stress charts; the remaining task
is a uniform reduction from any valid 17-packing survivor into one of the
covered signed charts, plus the independent weighted-cell cover and joint-cut
certifications.

The same script now also computes a conservative Lipschitz-padded robust
pair-chart diagnostic when candidate-cell radii are available.  Run, for
example:

```bash
python continuity-work/scripts/report_s17_covergap_stress_chart_cover.py \
  build/search/s17-outside-floor-cover-gap-refine5-smallradii.json \
  --max-coverage 1.267 \
  --max-clusters 40 \
  --out build/search/s17-covergap-stress-chart-cover-top40-robust.json

python continuity-work/scripts/report_s17_covergap_stress_chart_cover.py \
  build/search/s17-outside-floor-cover-gap-refine5-smallradii.json \
  --row-source candidate-cell-subboxes \
  --cell-subdivisions 2 \
  --max-coverage 1.267 \
  --max-clusters 40 \
  --out build/search/s17-covergap-stress-chart-cover-top40-subboxes2-robust.json
```

The first robust version overestimated common tilted-angle variation by using
the raw `theta_radius`; replacing that by the actual median interval of the
structured tilted angle fixed the subunit boxes but still left two broad
top-40 role-`4` boxes.  Those failures were artifacts of the selected-axis
padding: the relevant row `3-4`/`3-5` axes are tied with an equivalent
unoriented axis, and treating the tied competitor as independently variable
padded the axis gap up to about `0.0566`.  The current robust audit compares
axis margins directly and gives zero separation padding to identical or
opposite axes.  With that sharpening, the robust report gives:

- representatives below coverage `1.0`: `13/13` robust pair-chart-covered;
- representatives in the top-40 floor run: `40/40` robust pair-chart-covered;
- subunit candidate-cell corners: `104/104` robust pair-chart-covered;
- top-40 candidate-cell corners: `320/320` robust pair-chart-covered;
- top-40 candidate-cell subboxes at subdivision `2`: `320/320` robust
  pair-chart-covered.

The report now records bottleneck slack for the best robust covering
certificate on each row.  In the top-40 representative run, the worst best
robust signed-projection lower bound is about `0.7251`, attained at cluster
`18`, role `4`, using the original core-stress certificate.  In the top-40
cell-corner run, the corresponding worst lower bound is about `0.7051`, again
at cluster `18`, role `4`; for the subdivision-`2` subbox run it is about
`0.7293`.  The best covering certificate has robust selected-axis gap upper
bound `0` in these summaries, so the bottleneck for turning this into a formal
box certificate is not numerical margin but replacing the float Lipschitz
audit by rational/interval inequalities.

This still is not a formal interval certificate, because it uses floating
Lipschitz padding, but the finite robust diagnostics no longer identify any
sampled cover-gap box that needs a new signed stress chart or local
subdivision for chart-entry reasons.

The original cover-gap report retained only the first `40` of the `158`
sampled uncovered clusters below floor `1.267`.  Regenerating it with all
clusters retained:

```bash
python continuity-work/scripts/report_s17_outside_floor_cover_gap.py \
  build/search/s17-adaptive-low-coverage-cell-probe-refine5-floor1p267.json \
  --outside-floor 1.267 \
  --choice near-loss \
  --max-loss 0.08 \
  --cluster-radius 0.12 \
  --xy-radii 0.00025,0.0005,0.001,0.002,0.005,0.01,0.02 \
  --theta-radii 0.00025,0.0005,0.001,0.002,0.005,0.01,0.02 \
  --keep-clusters 200 \
  --out build/search/s17-outside-floor-cover-gap-refine5-smallradii-allclusters.json

python continuity-work/scripts/report_s17_covergap_stress_chart_cover.py \
  build/search/s17-outside-floor-cover-gap-refine5-smallradii-allclusters.json \
  --max-coverage 1.267 \
  --max-clusters 200 \
  --out build/search/s17-covergap-stress-chart-cover-allclusters-robust.json
```

On this full sampled cover-gap set, `155/158` representative clusters map to
core roles, and all `155/155` tested core-role clusters are robust
pair-chart-covered.  The worst best robust signed-projection lower bound is
about `0.6348`, at cluster `71`, role `4`, using the role-`13` adjacent
certificate.  The remaining `3` representative clusters map to appendage
roles rather than the 15-core chart:

- cluster `76`: role `16`, coverage `1.0186`, robust lower `1.0057`;
- cluster `98`: role `2`, coverage `1.0446`, robust lower `1.0122`;
- cluster `147`: role `16`, coverage `1.1744`, robust lower `1.1744`.

Thus the current stress-chart reduction covers the whole sampled core-role
cover-gap set, not just the first forty clusters.  The residual sampled
outside-floor issue has narrowed to three appendage-role clusters and to
formalizing the core-role robust chart audit.

The appendage residual is small enough to isolate in the cell model.  The
cover-gap augmentation script can filter by nearest anchor role:

```bash
python continuity-work/scripts/augment_s17_cells_from_cover_gap.py \
  build/search/s17-adaptive-cell-refine5-role-corecuts8-extensioncuts.json \
  build/search/s17-outside-floor-cover-gap-refine5-smallradii-allclusters.json \
  --max-clusters 200 \
  --max-coverage 1.267 \
  --role-kind appendage \
  --out build/search/s17-adaptive-cell-refine5-plus-appendage-covergap.json
```

This adds exactly the three appendage-role cells above, raising the cell count
from `611` to `614` and adding `408` pair incompatibilities involving the new
cells.  Without new joint cuts, the target-floor integer gap drops from the
base `+0.009259295400958933` to `-0.01851388969795309`; the selected MILP
skeleton uses new cell `613`, corresponding to cluster `147` and appendage role
`16`.  The first sampled MILP crossing then shifts to outside floor `1.3`,
while the LP crossing remains at `1.337`.

Running the existing MILP skeleton cutter on this appendage-only augmentation,

```bash
python continuity-work/scripts/cut_s17_cell_milp_skeletons.py \
  build/search/s17-adaptive-cell-refine5-plus-appendage-covergap.json \
  --outside-floor 1.267 \
  --max-iterations 8 \
  --starts 8 \
  --max-core-size 6 \
  --time-limit 20 \
  --cut-unextendable \
  --out build/search/s17-plus-appendage-milp-skeleton-cuts.json
```

recovers the original sampled target-floor crossing after `5` new local
infeasible MILP core cuts.  All five are pair cuts between the cluster-`147`
appendage cell `613` and one nearby low-right core alternative:
`[39,613]`, `[38,613]`, `[40,613]`, `[42,613]`, and `[41,613]`, with sampled
minimum margins from about `-0.0744` to `-0.0573`.  After those cuts the MILP
gap at outside floor `1.267` is again `+0.00925929540095538`; the LP relaxation
is unchanged at the old role-cut gap and still needs a different branchless
aggregate inequality.  Thus the three appendage clusters are not a new broad
completion phenomenon in the sampled model: they reduce to a small set of
appendage-vs-core pair exclusions, with the main proof burden still on the
core-role continuum cover and its robust signed-chart certificate.

Those five appendage-vs-core pair exclusions also pass a direct subbox-padded
pair audit, not just the local optimizer used by the MILP cutter:

```bash
python continuity-work/scripts/audit_s17_pair_incompatibility_subboxes.py \
  build/search/s17-plus-appendage-milp-skeleton-cuts.json \
  --pairs '39,613;38,613;40,613;42,613;41,613' \
  --left-subdivisions 2 \
  --right-subdivisions 1 \
  --out build/search/s17-appendage-pair-subbox-audit.json
```

The full-cell padded test misses these pairs by only `0.0059..0.0232`, but
splitting the broad core-side cell into `2 x 2 x 2` subboxes proves all `40/40`
subbox pairs padded-incompatible.  The worst subbox margin-plus-pad is about
`-0.008435891699565018`, again for `[42,613]`.  The direct machine-interval
axis audit also proves all `40/40` subbox pairs incompatible, with worst
interval axis-margin upper bound about `-0.027530168763102103`.  This is still
a floating interval diagnostic rather than a rational interval certificate, but
it makes the appendage repair a small direct pair-certificate target rather
than an opaque joint local-core target.

## Proof Gap

This is a sampled obstruction, not a certificate.  A proof needs four uniform
replacements:

1.  A certified outside-floor cover: every placement outside the adaptive
    cells has weighted coverage at least `1.267`, including the robust
    core-role chart boxes and the three appendage-role residual cells above.
2.  Certified cell incompatibility/family cuts over the expanded cells.
3.  Certified local-core infeasibility for the role-local cuts, especially the
    thin-margin cores listed above.
4.  Certified completion-capacity bounds for role-capacity cuts, especially
    the slack-`1` capacity cuts listed above.
