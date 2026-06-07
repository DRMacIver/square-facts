# Open Questions

## Main Continuity Question

Are all threshold functions

```tex
\mathcal T_k(a)=\min\{b:\Nmax(a,b)\geq k\}
```

continuous?

Known structural facts:

- `\mathcal T_k` is nonincreasing, lower semicontinuous, and right-continuous.
- For fixed `k`, its graph is semialgebraic, so it has only finitely many
  discontinuities.
- A discontinuity is equivalent to a positive flat interval and to a
  positive-width inactive width minimizer.
- Any discontinuity has an algebraic inactive-minimizer witness.
- After support-sign regularization, every branchwise obstruction is forced
  into a tilted stressed cycle or a horizontal selected-axis spanning stress.

## Center-Triangle Perimeter Lead

Earlier notes suggested a stronger three-square statement: for three
interior-disjoint unit squares, the triangle of their centers might always
have perimeter at least `1 + sqrt(5)`.  The old proof does not actually reach
that claim.

Status: keep as an open question, but do not use it as a continuity proof
ingredient for now.

Possible weaker target: formulate the relaxed "one fixed square plus two
points outside its rounded extension" problem carefully and determine the true
sharp perimeter lower bound.

## Algebraic Branch Question

For a fixed contact graph or active type and fixed width, is the minimal
height of a packing with that type always algebraic over the width?

Current answer in the chapter: yes in the relevant semialgebraic branch sense.
The more useful open direction is whether discriminants or resultants can
detect inactive-minimizer walls without enumerating all branches.  See
`branch-control-status.md` for the current separation between algebraic branch
control and the remaining geometric squeeze/stress proof.

## Minimal Bad Stress Motifs

Can a computational search enumerate minimal stress certificates rather than
minimal bad packings?

Desired output would be a small list of stress-support motifs with exact
sign, support-radius, and projection-balance data.  Such motifs would be
proof targets; a contact-graph catalogue would not be.

## Balanced Side-Return Excursions

Repeated exposed-side vertices in a single-source horizontal tree path contain
a balanced side-return excursion.  The open question is whether every such
excursion either squeezes or forces an attachment/off-path spanning component
that can be treated independently.
