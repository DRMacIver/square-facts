# Tilted Gate Targets

This note records the current endpoint of the clean tilted-cycle split after
the triangular singleton residual was eliminated.  It is a target map, not a
new proof module.

## Current Endpoint

The relevant TeX package is now:

- `cor:clean-side-transitions-small-or-support-constrained`;
- `cor:clean-tilted-cycles-large-support-or-repeated-small-gates`;
- `cor:clean-tilted-cycles-three-gate-branches`;
- `cor:triangular-singleton-residual-impossible`;
- `cor:singleton-near-verticality-adjacent-or-buried`;
- `cor:singleton-near-verticality-side-class-refinement`;
- `cor:nonadjacent-near-verticality-long-superdiagonal-singleton`;
- `cor:nonadjacent-singleton-adjacent-tangential-work`.

The post-residual singleton refinements now live in
`tex/04b3-singleton-gate-refinements.tex` and
`tex/04b4-buried-singleton-endpoints.tex`, keeping `04b2` focused on the
cycle-level gate split.  The former contains the adjacent/buried
near-verticality and high-work reductions; the latter contains the
phantom-pruned transport split and exact-threshold endpoint packages.

In a clean one-sign tilted cycle of length at least three, at least one of the
following occurs.

1. **Large support-constrained gate.**  Some side transition has both adjacent
   tangencies larger than \(1/\sqrt2\), and the transport/support alternatives
   force explicit support-diagonal side data.
2. **Two small transition-adjacent edges.**  There are two distinct edges
   adjacent to side-transition vertices with \(|t_q|\leq1/\sqrt2\).
3. **Singleton near-vertical gate.**  There is a unique small
   side-transition-adjacent edge forming an isolated one-edge side excursion,
   and some complementary edge has \(|(m_q)_x|<1/2\).

The old fourth-looking possibility, a triangular singleton residual with no
near-vertical complementary edge, is gone.  The contradiction is scalar:
horizontal closure bounds complementary tangential work by \(<1\), while
vertical closure requires \(>1\).

The singleton endpoint has one further useful split.  Either the
near-vertical complementary edge is adjacent to one of the two side-transition
vertices, or it is buried in the internal complementary run.  In the buried
case the singleton edge is on the \(\ell\)-winning side, the cycle has length
at least four, and the whole internal run has total horizontal lean
\[
  \sum X_q < \sqrt2-1.
\]
This is much stronger than merely having one \(X_q<1/2\), but it is not a
local side-transition statement.

The side-class refinement says more precisely:

- if the singleton edge is on the \(|t|\)-winning side \(I_-\), then the two
  transition-adjacent complementary edges have total horizontal lean below
  \(1\);
- if the singleton edge is on the \(\ell\)-winning side \(I_+\), then either
  a transition-adjacent complementary edge is near vertical, or the buried
  internal run has total horizontal lean \(<\sqrt2-1\).

In the nonadjacent/buried case, the singleton edge itself becomes rigid:
\[
  \ell_pX_p>1+\sum_{q\in J}X_q,\qquad
  X_p>1/\sqrt2,\qquad
  \ell_p>1,\qquad |t_p|/\ell_p<1/\sqrt2 .
\]
The two complementary edges adjacent to the side-transition vertices also
carry definite \(|t|\)-weighted horizontal work:
\[
  |t_{p-1}|X_{p-1}+|t_{p+1}|X_{p+1}>1/\sqrt2 .
\]
Thus the buried branch is not just "some near-vertical edge away from the
gates"; it pairs a long superdiagonal singleton edge with a very shallow
internal complementary run, while the two gates still spend a fixed amount of
large adjacent tangential work.

## What This Means

The branch is now genuinely geometric.  The relaxed scalar model still shows
that not every clean tilted cycle has a large gate, but the small-gate
survivors are no longer arbitrary:

- two-small-edge survivors must place at least two small tangencies at
  side-transition vertices;
- singleton survivors either put a \(30^\circ\)-near-vertical axis directly
  at one of the two side-transition gates, or contain an internal
  complementary run whose total horizontal lean is \(<\sqrt2-1\).
- projection-realized survivor edges must satisfy \(|t_q|\leq\ell_q\).  An
  edge with \(|t_q|>\ell_q\) is not a true square-boundary contact, but a
  phantom tight side-axis separator.  The new pruning lemma
  `lem:phantom-tight-separators-can-be-made-inactive` says such a pair admits
  a quarter-turned strict separator, so this active equality can be made
  inactive in a replacement chart.  This has now been propagated to the
  branchwise obstruction normal form by
  `cor:support-sign-regular-obstruction-charts-can-be-phantom-pruned`: the
  tilted branch may be studied in a support-sign regular, phantom-pruned chart
  with no phantom positively stressed tilted edges.

So the next contradiction should not be another global closure identity.  It
should use contact realization, transport choices, or angular compensation at
the side-transition vertices.

## Near-Term Proof Targets

1. **Adjacent near-vertical singleton gate.**  Show that a side transition
   adjacent to a near-vertical complementary selected axis cannot be clean
   unless it exports transport in a way that triggers the large-gate support
   tests or outside angular compensation.
2. **Buried near-vertical run.**  Use the pair of bounds
   \(\sum_{q\in J}X_q<\sqrt2-1\) and
   \(\ell_pX_p>1+\sum_{q\in J}X_q\) to prove that the long superdiagonal
   singleton edge, shallow internal run, and fixed adjacent tangential work
   either admit a pathwise squeeze or must pass near-verticality back to a
   side-transition-adjacent edge through contact realization constraints.
3. **Two-small-edge placement.**  Prove that two distinct small
   transition-adjacent tangencies either force a singleton-style near-vertical
   local picture after passing to a subarc, or require two separated
   compensation vertices.
4. **Compensation feed.**  If clean angular opposition fails at one of these
   gates, identify the outside stressed/contact terms as a horizontal-span
   feed or as another already-normalized stress component.
5. **Pruned buried gate work.**  In the buried singleton branch,
   `cor:phantom-pruned-buried-singletons-high-adjacent-work` now says that
   both transition-adjacent complementary edges satisfy
   \(1/\sqrt2<|t_q|\leq\ell_q\), have \(X_q\geq1/2\), and carry more than
   \(1/\sqrt2\) total \(\ell\)-weighted horizontal work.  The next contact
   realization step should use these two realized high-work gates together
   with the shallow internal complementary run.
6. **High-transport singleton gate.**  At either singleton side transition,
   `cor:high-transport-singleton-gates-constrain-small-edge` says that if the
   high adjacent complementary normal is transported by the turning square,
   the small singleton edge must supply the opposite torque: either
   \(\varepsilon S_p>|t_p|\) in the transported-small case, or an exported
   support offset of opposite sign.  This is the first local constraint that
   couples the high gate to the singleton edge rather than treating the high
   edge alone.
7. **Double high transport pins the singleton supports.**  If both high
   transition-adjacent complementary normals are transported with their
   side-transition squares, then
   `cor:double-high-transport-singleton-pins-both-supports` applies the
   preceding gate condition at both ends of the singleton edge.  The endpoint
   that owns the singleton normal has a dominating transported support
   correction, the other endpoint has an exported support offset of opposite
   sign, and the singleton tangency is strictly below \(1/\sqrt2\).  Thus
   double high transport is a two-ended support-sign pattern, not two
   independent large gates.
8. **Threshold singleton gates export a high normal.**  The contraposition is
   now named as `cor:threshold-singleton-gates-export-high-normal`: if the
   singleton tangency attains \(|t_p|=1/\sqrt2\), then at least one high
   transition-adjacent complementary normal is exported away from its
   side-transition square.  Thus the equality case cannot sit in the
   double-high-transport support pattern.
9. **Phantom-pruned transport split.**  The current buried endpoint is
   `cor:phantom-pruned-buried-singletons-transport-split`: after phantom
   pruning, either a realized high transition-adjacent complementary normal
   with \(1/\sqrt2<|t_q|\leq\ell_q\) and \(X_q\geq1/2\) is exported from its
   side-transition square, or both high adjacent normals are gate-transported
   and the singleton edge has the two-ended pinned support pattern with
   \(|t_p|<1/\sqrt2\).
10. **Exact-threshold buried singleton.**  If the singleton edge has
    \(|t_p|=1/\sqrt2\), the pinned strict branch is impossible.  Thus
    `cor:threshold-buried-singletons-realized-exported-high-normal` leaves a
    realized high exported normal as the only local transport survivor in the
    phantom-pruned buried branch.
11. **Exact-threshold high transport exports the singleton.**  The local gate
    rule `cor:exact-threshold-high-transport-exports-singleton` says that if
    an exact-threshold singleton gate has its high adjacent normal transported
    by the side-transition square, then the singleton normal itself must be
    exported at that endpoint and its fixed support offset has sign opposite
    to \(\varepsilon\).  Thus exact-threshold gates do not allow both
    incident normals to be gate-transported.
12. **Exact-threshold exported high gates are still constrained.**  The
    complementary local rule
    `cor:exact-threshold-exported-high-gates-support-constrained` says that
    if the high adjacent normal is exported at an exact-threshold gate, then
    either the transported singleton forces the exported high support offset
    to have nonpositive \(\varepsilon\)-sign, or both incident normals are
    exported and their fixed support offsets are zero or opposite.
13. **Exact-threshold exported high support-diagonal test.**  The sign rule is
    now translated by
    `cor:exact-threshold-exported-high-gates-support-diagonal-tests`: the
    exported high normal lies on the nonpositive \(\varepsilon J\)-side of
    the turning square's chosen support diagonal, or in the double-export
    case the two fixed-normal support projections are zero or opposite.
14. **Exact-threshold buried export patterns.**  The packaged split
    `cor:exact-threshold-buried-singletons-export-patterns` says that the
    phantom-pruned exact-threshold buried case has two realized high adjacent
    edges and only three transport patterns: both highs exported, left high
    exported plus singleton exported at the right gate, or right high exported
    plus singleton exported at the left gate.

The most promising first TeX lemma is a local side-transition statement:

> In a clean side transition with one incident selected axis satisfying
> \(|(m_q)_x|<1/2\), the isolated two-edge angular balance is impossible under
> double transport by the turning square; hence the gate must export an
> incident normal or use outside compensation.

This only attacks the adjacent branch.  The buried branch needs a different
lemma: a complementary subrun whose total horizontal lean is \(<\sqrt2-1\)
should either admit a direct local squeeze or force a nearby side-transition
gate after contracting nearly vertical internal contacts.

There is a caveat.  The current double-transport lemma
`cor:clean-transported-side-transitions-small-tangency` only obstructs a side
transition when both adjacent tangencies are larger than \(1/\sqrt2\).  A
singleton gate already has the small singleton edge \(p\), so near-verticality
of the other incident edge does not by itself contradict double transport.
The adjacent-gate target needs one extra input, for example a sharper support
offset estimate on the near-vertical edge, a sign restriction from the side
class, or a way of coupling the two side-transition vertices across the
singleton edge.
The double-high corollary gives the first such coupling in the buried branch:
if both high adjacent edges are transported by the gate squares, the singleton
edge must simultaneously satisfy a strict transported support inequality at
one endpoint and an opposite fixed support sign at the other.  Its
contrapositive isolates the endpoint small case: an exact-threshold singleton
must export at least one high adjacent normal.
The packaged transport split is now the best local target for the buried
case: eliminate either the exported realized high normal, or the pinned
strict singleton support pattern.
The exact-threshold subcase needs only the exported realized-high-normal
branch.
At the remaining gate where a high adjacent normal is gate-transported, the
singleton normal is forced into the exported support-sign pattern by
`cor:exact-threshold-high-transport-exports-singleton`.
Equivalently, the exact-threshold buried branch is now reduced to a double
high-export pattern or a one-high-export pattern with an opposite-sign
singleton export at the other side-transition gate.
At the gate where the high normal itself is exported,
`cor:exact-threshold-exported-high-gates-support-constrained` supplies the
remaining local support-offset constraint: weak opposite sign if the
singleton is transported there, or zero/opposition if both incident normals
are exported there.
The equivalent geometric form is
`cor:exact-threshold-exported-high-gates-support-diagonal-tests`, which puts
the exported high normal on a prescribed side of the turning square's support
diagonal unless the support direction is exactly diagonal.
