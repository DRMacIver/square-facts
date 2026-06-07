# Web Search: Tangency Varieties and Critical Values

Search date: 2026-06-07.

This pass followed one new lead from the broader literature search: whether
semialgebraic local-minimum and critical-value theory can replace some of the
finite-order squeeze bookkeeping at an inactive minimizer.

## Searches Run

Representative queries:

```text
"tangency variety" "semialgebraic" local minimizer polynomial optimization
"local minimizers" "semi-algebraic" "tangency variety"
"critical values" "definable" "optimization problems" "Lagrange"
"there may be only finitely many critical values" "semi-algebraic" "Lagrange"
```

## Main Takeaway

This does not give a continuity theorem.  It does, however, give a useful
language for a possible next compression of the local obstruction proof:

- an inactive jump wall is a local minimum of the width/span objective on a
  semialgebraic feasible branch;
- failure of first-order squeezing is already represented by the current
  Fritz-John/Gordan stress certificates;
- higher-order or singular failures might be organized as tangency branches
  of a semialgebraic objective, rather than by manually chasing every active
  chart degeneration;
- definable critical-value theorems support the existing conclusion that bad
  values are finite/tame, but they do not prove the required one-sided
  openness.

So the practical use is diagnostic, not decisive: a tangency-variety
formulation may help identify which finite-order squeeze failures actually
need geometric work, but it is not a black-box proof of left continuity.

## Sources Checked

Tien-Son Pham's "Local minimizers of semi-algebraic functions from the
viewpoint of tangencies" characterizes local minimizers using tangency
varieties and relates isolated local minimality to sharpness, metric
subregularity, and a Lojasiewicz gradient exponent.  This is the closest match
to our finite-order squeeze problem.  In our language, a survivor inactive
minimizer should lie on a tangency branch of the width objective restricted to
the active semialgebraic packing set.

Source: <https://arxiv.org/abs/1901.01698>

Ha and Pham's "Solving polynomial optimization problems via the truncated
tangency variety and sums of squares" uses tangency varieties to compute global
infima of polynomial functions on semialgebraic sets, including unattained
infima.  This is relevant if we later isolate a small survivor motif and want
an exact or SOS-backed certificate, but it is too computational and too
general to settle the continuity question directly.

Source: <https://doi.org/10.1016/j.jpaa.2009.03.014>

Ioffe's "The principle of Lagrange and critical values of optimization
problems" is a useful citation lead.  Bibliographic abstracts report a
finiteness theorem for critical values in normal mathematical programming
problems with semialgebraic or more generally definable structure.  I did not
find an accessible primary copy in this pass, so this should not be cited in
the proof text until checked directly.

Bibliographic lead: <https://eurekamag.com/research/099/379/099379309.php>

Bolte, Hochart, and Pauwels' semialgebraic-programming genericity material is
another warning about constraint qualifications.  Generic perturbations often
have regularity properties, but our possible discontinuity is precisely a
nongeneric branch wall, so generic regularity cannot be used as a proof.

Source: <https://doi.org/10.1137/16M1133889>

## Consequence For The Continuity Project

The current branch-control chapter should not be reopened just to cite
tangency theory.  The more useful move would be a separate local lemma, if
needed later:

> For a fixed finite active chart, a nonsqueezable inactive minimizer lies on a
> semialgebraic tangency branch of the width objective restricted to the chart
> realization set.  Regular points of that branch give the existing KKT stress
> certificates; singular points can be stratified and treated by the same
> argument on a lower-dimensional stratum.

This lemma would be bookkeeping.  It might reduce repeated "take the first
nonzero term of an analytic branch" arguments, but the remaining tilted-cycle
and horizontal-span stress motifs still require square-specific geometry.
