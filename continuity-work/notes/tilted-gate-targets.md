# Tilted Gate Targets

This note records the current endpoint of the clean tilted-cycle split after
the triangular singleton residual was eliminated.  It is a target map, not a
new proof module.

## Current Endpoint

The relevant TeX package is now:

- `cor:clean-side-transitions-small-or-support-constrained`;
- `cor:clean-tilted-cycles-large-support-or-repeated-small-gates`;
- `cor:clean-tilted-cycles-three-gate-branches`;
- `cor:triangular-singleton-residual-impossible`.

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

## What This Means

The branch is now genuinely geometric.  The relaxed scalar model still shows
that not every clean tilted cycle has a large gate, but the small-gate
survivors are no longer arbitrary:

- two-small-edge survivors must place at least two small tangencies at
  side-transition vertices;
- singleton survivors must route the two torque-gated side transitions around
  one small edge and a complementary selected axis within \(30^\circ\) of
  vertical.

So the next contradiction should not be another global closure identity.  It
should use contact realization, transport choices, or angular compensation at
the side-transition vertices.

## Near-Term Proof Targets

1. **Near-vertical singleton gate.**  Show that a side transition adjacent to a
   near-vertical complementary selected axis cannot be clean unless it exports
   transport in a way that triggers the large-gate support tests or outside
   angular compensation.
2. **Two-small-edge placement.**  Prove that two distinct small
   transition-adjacent tangencies either force a singleton-style near-vertical
   local picture after passing to a subarc, or require two separated
   compensation vertices.
3. **Compensation feed.**  If clean angular opposition fails at one of these
   gates, identify the outside stressed/contact terms as a horizontal-span
   feed or as another already-normalized stress component.

The most promising first TeX lemma is a local side-transition statement:

> In a clean side transition with one incident selected axis satisfying
> \(|(m_q)_x|<1/2\), the isolated two-edge angular balance is impossible under
> double transport by the turning square; hence the gate must export an
> incident normal or use outside compensation.

This would connect the new near-vertical endpoint back to the existing
transport/support-sign machinery in `04b1`.
