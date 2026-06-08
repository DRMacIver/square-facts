# discontinuity-search

A parallel, anytime search for discontinuities in the square-packing threshold
functions, separate from but inspired by `tools/packing_search`.

## What it does

Recall `N_max(a,b)` = the maximum number of interior-disjoint, arbitrarily
rotated unit squares whose **centers** lie in `[0,a] × [0,b]`, and the threshold
`T_k(a) = min{ b : N_max(a,b) >= k }`, which is monotone nonincreasing in `a`.
For each count `k` and each width `a` where the atlas shows `T_k(a) <= 5`, this
tool traces the boundary curve `b = T_k(a)` as an **ordered chain of
interval-certified `k`-packings** whose consecutive points are within **max-norm
`0.01`** (i.e. `|Δa| <= 0.01` *and* `|Δb| <= 0.01`).

Where the chain can be continued in `0.01` steps everywhere, that is positive
evidence of continuity (including across continuous-but-very-steep gradients).
Where it cannot be bridged within `0.01` in *either* coordinate — even as the
step shrinks to a floor, and after the per-item time budget — the tool emits a
bracketed **candidate discontinuity**. This is always a candidate, never a
proof: a failed anneal does not prove infeasibility.

The atlas is **never modified**. Every certified packing is written to the log
directory.

## How it works

- **Feasibility oracle**: f64 simulated annealing (copied from `packing_search`),
  seeded by continuation from a neighbouring packing, then interval-certified
  with `inari` (copied from `certify-packing`, with the on-grid requirement
  dropped because boundary points are off-grid). Certified iff every pairwise
  separating-axis margin has a strictly positive lower bound and the centers lie
  in the rectangle.
- **Two boundary primitives**: smallest certifiable height at a fixed width
  (`boundary_b_at_a`) and smallest certifiable width at a fixed height
  (`boundary_a_at_b`), each by bisection over an atlas-seeded bracket. The tracer
  steps along `a` where the curve is shallow and along `b` where it is steep, so
  near-vertical stretches are handled symmetrically. A confident candidate jump
  requires *both* primitives to certify far-side points that exceed the box even
  at the step floor.
- **Scheduler**: worker threads (`--jobs`) randomly claim a *frontier* (an active
  chain endpoint, with lease tokens to avoid duplication), work it for a bounded
  `--per-claim-seconds`, then advance / finish / block / requeue. Chains seeded
  from different widths merge when their accepted points fall within the box.
  Shutdown is by global `--seconds` wall-clock budget.

## Usage

```bash
# Trace every feasible count over the full range, until completion, 8 workers.
discontinuity-search --log-dir build/discontinuity-search --jobs 8

# A band of counts over a sub-range, with interior seeds for parallelism.
discontinuity-search --k 6..=9 --a-min 1.2 --a-max 2.2 --seed-stride 20 \
    --jobs 6 --log-dir build/disc-band

# Re-certify a logged witness with interval arithmetic (off-grid friendly).
discontinuity-search --recertify build/discontinuity-search/k3/witnesses/<file>.json
```

Or via make: `make discontinuity-search DISCONTINUITY_ARGS="--k 5..=12 --jobs 8"`.

By default the tool **runs until completion** (every frontier resolved, blocked,
or out of range); pass `--seconds N` for an optional wall-clock cap.

Key flags: `--k` (`3`, `5,7,22`, or `3..=30`; default all feasible counts),
`--max-norm` (the metric, default `0.01`), `--step-floor`, `--height-tol`,
`--feas-seconds` (warm seeded probe budget) and `--cold-seconds` (cold
first-feasible search budget at a fresh seed; both scale up with `k`),
`--per-claim-seconds`, `--cert-slack-factor`, `--seed-stride`, `--a-min`/`--a-max`,
`--contained`.

Tracing is split into a **cold** phase (find the first certified `k`-packing at
a seed width, the expensive part, governed by `--cold-seconds`) and **warm**
continuation (each subsequent boundary point is seeded from its neighbour and is
cheap). Cold starts are minimised: a fresh chain warm-starts from a known
same-count packing when one exists, otherwise bootstraps from the count below by
adding a square, so only the very first packing found for a count is genuinely
cold. Budgets scale with `k` because denser packings need more annealing.
Reaching high-`k` regions and *improving* loose atlas bounds there is limited by
how well the annealer can pack — it will match/extend known constructions near
its frontier but will not, on its own, beat hard record packings.

**Where it searches.** By default the tool only traces counts/widths the atlas
leaves **unresolved** (`lower < k <= upper`) — these are the only cells where
tracing `T_k` can find a new lower bound or a discontinuity. Counts the atlas
already pins down exactly (e.g. `k <= 4`, whose thresholds are proven) are
skipped entirely, and a chain stops as soon as it marches into a cell the atlas
already resolves. (Without this, the search drowns in the trivial low-`k`
boundaries and never reaches the interesting region.) Pass `--k` to override the
count selection.

**Known packings / resume.** At startup the tool ingests already-known
packings to warm-start chains: the committed witness directory
(`witnesses/candidates`, or `s_witnesses/candidates` when `--contained`) and
whatever is already in the `--log-dir` — so re-pointing at the same log directory
**resumes** (the prior run's logged packings are reused, not rediscovered).
Each ingested packing is interval-**recertified on load** as a cheap sanity
check; any that fail are dropped. A fresh chain seed warm-starts from the
nearest known packing of the same count (or a `k-1` bootstrap) before falling
back to a construction seed. The annealer's seed is the densest packing across
**all standard construction families** — the rotated-lattice/axis grid plus
explicit generators for rectangular sheared grids, the corner-centre family
(tiled and half-tiled), the alternating 45° chain, the two-column odd chain, and
a one-level boundary-row stack — so cells whose atlas lower bound comes from one
of those families get a strong seed instead of relying on cold annealing to
rediscover it.

**Seeding and order.** Chains are seeded at the *apparent jumps* of each
threshold (the near-vertical steps in `T_k`, i.e. the candidate discontinuities)
as well as the range extremes and an optional `--seed-stride`. `--order ease`
(default) works the cheapest packings first so the search makes steady progress;
`--order jump` works the largest apparent jumps first. Note a large jump is a
tight near-threshold packing and so is *hard* to certify — `--order jump`
therefore certifies very little early on. Because chains are seeded at the jumps
in either mode, the discontinuities are investigated regardless of order.

## Output (`--log-dir`)

```
k<k>/packings.jsonl        every certified packing (probes included), one witness per line
k<k>/witnesses/*.json      accepted boundary points (and gap brackets) as standalone witnesses
k<k>/chain.jsonl           ordered boundary chain; each line has max_norm_to_prev (<= 0.01)
k<k>/discontinuities.jsonl candidate discontinuities with bracketing witnesses + shrink traces
status.json                periodic run status (per-k accepted/pending/blocked, a_covered, total_certs)
```

Witness records are a superset of the `packing_search` witness schema, using the
exact decimal coordinates that were certified, so they re-certify bit-for-bit via
`--recertify`. (The repository's `certify-packing` requires on-grid coordinates
and so will reject these off-grid witnesses by design; use `--recertify`.)

## Importing improved lower bounds into the atlas

`scripts/import_discontinuity_lowers.py` scans a log directory, finds certified
packings whose rounded-up grid cell beats the current atlas lower bound,
re-validates each with interval arithmetic (`--recertify`), and writes them into
the committed `witnesses/candidates/` + `witnesses/certificates/` directories
(or `s_witnesses/` for contained packings) in the exact format the standard
atlas importer consumes. It then runs `make atlas-sources` so the bounds enter
through pure source-import + closure; it never edits `bounds.csv` directly.

```bash
# Report what would be imported (no writes):
python scripts/import_discontinuity_lowers.py build/discontinuity-search --dry-run

# Write certificate files and update the atlas:
make atlas-discontinuity-lowers DISCONTINUITY_LOG=build/discontinuity-search
```

A packing of `k` squares in `[0,a]x[0,b]` proves the bound at the smallest grid
cell `(A,B)` with `A>=a`, `B>=b` (rounding up is the conservative direction for
a lower bound).
