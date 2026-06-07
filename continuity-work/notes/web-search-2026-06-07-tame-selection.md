# Web Search: Tame Set-Valued Continuity and Selection

Search date: 2026-06-07.

This pass asked whether semialgebraic or o-minimal set-valued analysis gives
a black-box left-continuity theorem for the threshold functions
`\mathcal T_k(a)`.  The answer appears to be no.  The useful output is a
cleaner diagnosis of exactly where the missing hypothesis sits.

## Searches Run

Representative queries:

```text
semialgebraic multifunction lower semicontinuity definable selection theorem
semialgebraic set-valued map lower hemicontinuity definable continuous selection
Hardt triviality semialgebraic family fibers projection continuity selection
o-minimal definable choice continuous selection set-valued maps semialgebraic
Continuity of set-valued maps tame geometry semialgebraic
```

## What the Literature Says

Daniilidis--Pang prove a generic-continuity theorem for closed-valued tame
set-valued maps: in the semialgebraic/o-minimal setting, continuity holds
away from a lower-dimensional exceptional set.  This fits our existing branch
picture.  It does not prove continuity at the exceptional widths, and those
exceptional widths are exactly where a threshold jump could live.

Lee--Pham give a sharper variational-analysis formulation for semialgebraic
set-valued maps with closed graph.  In their setting, openness of the map
from its domain to its range is equivalent to metric regularity and to lower
pseudo-Holder continuity of the inverse correspondence.  Translated to the
packing problem, this says the missing left-continuity assertion is an
openness or lower-continuity assertion for the projected feasible set near the
wall.  That is not automatic; it is the local squeeze theorem.

Definable-selection results are also not enough.  Sokantika--Thamrongthanyalak
show that, under o-minimal hypotheses, certain existing continuous selections
can be chosen definably, and in one-dimensional source or target situations
continuous selections are equivalent to definable continuous selections.
Lerario--Rizzi--Tiberio emphasize that definable choices exist for
semialgebraic projections, but these choices need not supply the particular
continuous continuation through a wall that the threshold problem needs.

Hardt triviality gives finite topological control of fibers after partitioning
the parameter space.  For us this is another version of the same message:
over open cells the family is tame; discontinuity can only occur at cell
boundaries, and cell-boundary continuation is exactly the geometric problem.

## Consequence for the Continuity Project

The best black-box theorem one could hope for would have to prove something
like this:

> Near an inactive minimizer with slack height, the feasible-packing
> correspondence is open in the width direction, or its inverse admits a
> lower-continuous local selection with slightly smaller width.

But this is precisely the local squeezing statement already isolated in
`prop:clearance-directions-give-local-squeezes`,
`prop:inactive-minimizers-clearance-critical`, and the subsequent
Fritz-John/stress normal forms.  The tame literature justifies the reduction
to finitely many branch walls and explains why stresses are the right
certificate for failure of openness.  It does not eliminate the tilted-cycle
or horizontal-span stress branches.

The practical rule is:

- use semialgebraic/o-minimal material to justify finite branch-wall
  bookkeeping, algebraic witnesses, and generic continuity;
- do not expect definable choice or Hardt triviality to move a wall packing
  into smaller width;
- treat openness/lower-continuity hypotheses in set-valued theorems as
  restatements of the squeeze we still need to prove geometrically.

## Sources Checked

- Aris Daniilidis and C. H. Jeffrey Pang, "Continuity of set-valued maps
  revisited in the light of tame geometry", arXiv:0905.0373; Journal of the
  London Mathematical Society 83 (2011), 637--658.
  <https://arxiv.org/abs/0905.0373>
- Jae Hyoung Lee and Tien-Son Pham, "Openness, Holder metric regularity and
  Holder continuity properties of semialgebraic set-valued maps",
  arXiv:2004.02188; SIAM Journal on Optimization 31 (2021), 2710--2733.
  <https://arxiv.org/abs/2004.02188>
- Saronsad Sokantika and Athipat Thamrongthanyalak, "Definable continuous
  selections of set-valued maps in o-minimal expansions of the real field",
  Bulletin of the Polish Academy of Sciences. Mathematics 65 (2017), 97--105.
  <https://www.impan.pl/en/publishing-house/journals-and-series/bulletin-polish-acad-sci-math/all/65/2/111298/definable-continuous-selections-of-set-valued-maps-in-o-minimal-expansions-of-the-real-field>
- Antonio Lerario, Luca Rizzi, and Daniele Tiberio, "Quantitative approximate
  definable choices", arXiv:2409.14869; accepted in Mathematische Annalen.
  <https://arxiv.org/abs/2409.14869>

