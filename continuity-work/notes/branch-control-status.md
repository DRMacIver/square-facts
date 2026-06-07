# Branch-Control Status

This note records what the algebraic and semialgebraic branch material now
proves, and what it does not prove.  Its purpose is to keep the continuity
work from sliding back into contact-graph atlas chasing.

## What Is Settled

For each fixed `k`, the global feasible set

```tex
A_k=\{(a,b):\Nmax(a,b)\geq k\}
```

is closed, upward closed, and semialgebraic.  The threshold graph is therefore
semialgebraic.  The immediate consequences are:

- `\mathcal T_k` is nonincreasing, lower semicontinuous, and right-continuous
  (`prop:threshold-right-continuity`);
- any discontinuity is a left jump;
- for fixed `k`, only finitely many discontinuities can occur
  (`prop:threshold-semialgebraic-finiteness`);
- the graph is a finite union of analytic algebraic arcs and points
  (`prop:threshold-algebraic-branches`);
- any jump width, jump value, and left limit are real algebraic
  (`cor:threshold-jump-data-algebraic`);
- all transcendental widths are continuity points
  (`cor:transcendental-widths-continuity`);
- across all `k`, the possible bad widths form a countable subset of the real
  algebraic numbers (`cor:countably-many-bad-widths`).

This answers the fixed-width polynomial-root question in the useful local
sense.  If a refined active type is fixed, its realization set in `(A,B)` is
semialgebraic, and the lower boundary of its closure is piecewise algebraic
(`prop:fixed-active-type-algebraic-heights`).  If a bare contact graph is
fixed, the same statement holds only after taking the finite union over all
compatible active types (`cor:fixed-contact-graph-algebraic-height` and
`rem:contact-graphs-active-types`).

Thus, for fixed algebraic width, isolated branch optima have algebraic height.
For symbolic width, the right statement is algebraicity over `\mathbb Q(a)`.

## Why This Does Not Prove Continuity

Branch control says that a jump, if it exists, is tame and algebraic.  It does
not rule out jumps.  The missing implication is local and geometric:

> Every algebraic jump-wall packing with slack height must be squeezable left
> in width, or else impossible.

The semialgebraic theorem only says that the possible wall occurs on one of
finitely many analytic branches.  A finite lower envelope of tame branches can
still have a one-sided jump.  The follow-up search in
`web-search-2026-06-07-tame-selection.md` reinforces this: generic continuity,
Hardt triviality, definable choice, and semialgebraic metric-regularity
theorems all require the relevant openness or lower-continuity condition at
the wall.  For us that condition is not background; it is exactly the local
squeeze statement.

A later tangency-variety search,
`web-search-2026-06-07-tangency-critical-values.md`, points to a possible
bookkeeping improvement rather than a new proof route.  Semialgebraic local
minimizer theory can describe nonsqueezable active-chart wall points as
tangency branches of the width objective and can explain why critical values
are finite.  It still leaves the same geometric obligation: eliminate the
stress normal forms or turn them into a left squeeze.

In the current text, a discontinuity has already been converted into the
following equivalent forms:

- a positive flat interval for `\mathcal T_k`;
- a positive-width inactive width minimizer;
- a wall shelf where the open lower-left rectangle remains `k`-free;
- an algebraic inactive-minimizer witness with algebraic center and
  orientation data.

Primary labels:

- `cor:equivalent-discontinuity-forms`
- `prop:symmetric-shelf-at-jump`
- `prop:jump-inactive-width-minimizer`
- `prop:inactive-minimizers-flat-threshold-intervals`
- `cor:algebraic-inactive-minimizer-witnesses`
- `cor:inactive-minimizer-exclusion-equivalent-continuity`

So the actual target remains:

```tex
\text{No positive-width inactive width minimizers.}
```

That target is `conj:no-inactive-width-minimizers`.

## What A First Counterexample Would Look Like

If some `\mathcal T_k` is discontinuous and all lower thresholds are
continuous, then the `04a` reductions sharpen the wall:

- every open shelf height has exact lower-count collars
  (`cor:first-jump-exact-lower-count-collars`);
- every compact height interval inside the open shelf has a uniform exact
  lower-count collar (`cor:first-jump-uniform-shelf-collars`);
- the wall is a one-center capacity birth
  (`cor:first-jump-one-center-capacity-birth`);
- every shelf-height wall packing is braced against left squeezing
  (`cor:first-jump-wall-packings-braced-births`);
- minimal discontinuities are higher-count capacity births
  (`cor:minimal-discontinuities-higher-count-capacity-births`).

This matters because it separates two jobs.  Branch control can identify the
finite algebraic event.  The geometric proof must show that the wall birth is
not genuinely braced: either a primal squeeze exists, or the dual stress
certificate has one of the impossible normal forms.

## Proof Obligations After Branch Control

The current local package reduces an inactive minimizer to finite
Fritz-John/KKT alternatives in side-axis charts.  After support-sign
regularization, the proof obligation is not "enumerate contact graphs"; it is
to eliminate the stress normal forms that can witness failure of a local
squeeze.

The useful remaining obligations are:

1. Finish the tilted selected-axis cycle branch.
   The recent tilted-gate work has pushed this into large-gate, small-gate,
   and residual singleton-gate refinements.  The singleton branch now exposes
   a concrete adjacent-work requirement rather than an arbitrary drawing.

2. Finish the all-horizontal span-stress branch.
   The horizontal notes already isolate tree/path residuals, external
   blockers, side-return excursions, and spanning-component renormalization.
   The remaining task is to force a squeeze or a smaller independent stress
   component.

3. Use first-jump collars only as structure, not as a replacement proof.
   They can rule out proposed counterexample shapes when lower capacities are
   known, but they do not by themselves eliminate inactive minimizers.

4. Use the affine-squeeze diagnostics as filters.
   A minimal bad witness must have a non-rising contact
   (`cor:minimal-bad-witnesses-have-non-rising-contact`), so any candidate
   whose contacts all rise under vertical stretch is not a survivor.  Such a
   contact has at least one unit of horizontal separation
   (`lem:non-rising-tight-contacts-horizontal-work`), and therefore no jump
   width below `1` is possible (`cor:no-jumps-below-unit-width`).  In
   particular every threshold is continuous on `[0,1)`
   (`cor:thresholds-continuous-below-unit-width`), and the exact strip formula
   adds continuity at `1` (`cor:thresholds-continuous-up-to-unit-width`).
   Every positive-width inactive minimizer has width strictly larger than `1`
   (`cor:inactive-minimizers-have-unit-width`).

5. Use exact algebraic data and resultants only as filters.
   Discriminants or resultants may locate branch walls, but a branch wall is
   allowed by semialgebraic geometry.  The wall still needs a squeeze,
   impossible stress certificate, or explicit counterexample.

6. Reserve interval computation for tiny survivor families.
   The literature on rigorous interval packing suggests this can certify a
   small motif, but it is not a good substitute for the current reductions.

## Practical Consequence

The branch-control material should now be treated as closed bookkeeping unless
a specific gap is found.  The next proof-facing work should go into one of:

- tilted-gate residual motifs;
- horizontal spanning stress residuals;
- translating first-jump collar constraints into local stress exclusions;
- identifying a small survivor motif suitable for exact or interval
  certification.

The least promising direction is a bare contact-graph atlas.  It duplicates
the kind of case analysis the current project was meant to avoid, and the
existing algebraic result already extracts everything generally useful from
fixed active data.
