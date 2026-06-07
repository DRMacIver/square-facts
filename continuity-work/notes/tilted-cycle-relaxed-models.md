# Relaxed Tilted-Cycle Models

This note records a useful negative result for the tilted-cycle branch.  The
scalar closure identities already proved in TeX are strong, but they are not
strong enough by themselves to rule out directed tilted cycles.

## Relaxed Model

Forget the actual square-contact realization and keep only the data used by
the directed-cycle closure lemmas:

```tex
m_q \in S^1,\qquad (m_q)_y>0,\qquad
1\leq \ell_q\leq \sqrt2,\qquad t_q>0,
```

with directed edge displacements

```tex
\Delta_q=\ell_q m_q+t_qJm_q
```

and the cycle-closure equation

```tex
\sum_q \Delta_q=0.
```

This is exactly the scalar part of a one-sign tangency directed tilted cycle.
It includes the tangential-closure, downward-tangency, side-split, and
ratio-inversion bookkeeping, but it does not include:

- square-contact realizability;
- which square transports each selected side axis;
- support-vector signs and bounded support offsets;
- angular stationarity or outside angular compensation.

## Numerical Witness

A least-squares search found the following three-edge relaxed cycle.  The
closure residual is less than `2e-13`.

| q | `(m_q)_x` | `(m_q)_y` | `ell_q` | `t_q` | `t_q / ell_q` |
|---|----------:|----------:|--------:|------:|--------------:|
| 0 | -0.9993748044 | 0.0353553428 | 1.0617553079 | 1.2646691655 | 1.191111696 |
| 1 |  0.9993585138 | 0.0358128580 | 1.2048092754 | 0.0858660496 | 0.071269413 |
| 2 |  0.0056632514 | 0.9999839637 | 1.0968246500 | 0.1013702026 | 0.092421521 |

All tangential coefficients are positive, so there are no tangential
transitions.  No selected axis is vertical.  The selected axes lean to both
horizontal sides, and the side-to-side ratio inversion is visible:

```tex
\frac{t_0}{\ell_0} > \frac{t_1}{\ell_1}.
```

Thus the relaxed model satisfies the scalar conclusions of the one-sign
tangency analysis.  In particular, the contradiction cannot come merely from
the closure equations, downward tangency, side transitions, or ratio
inversion.

It also shows that large side-transition gates are not forced by the scalar
identities.  With positive tangential sign, the side transitions occur between
the negative-axis edge `0` and the two nonnegative-axis edges `1` and `2`.
Their adjacent tangency pairs are

```text
(t_2,t_0)=(0.1013702026, 1.2646691655)
(t_0,t_1)=(1.2646691655, 0.0858660496)
```

so each side transition has one small adjacent tangency.  In the current TeX
language, this witness lies entirely in the "small side-transition" branch of
`cor:clean-side-transitions-small-or-support-constrained`.  Therefore the
large-gate transport taxonomy is a conditional obstruction, not a scalar
existence theorem for large gates.

After the projection-realization filter
`cor:projection-realized-tilted-edges-ratio`, this witness has an additional
interpretation: edge `0` has

```text
t_0 / ell_0 = 1.191111696 > 1.
```

So it cannot be a directed cycle whose selected tight side-axis edges are all
true square-boundary contacts.  At least one selected equality would have to
be a phantom tight separator, meaning that the normal margin is tight while
the square projections miss in the tangential direction.  The pruning lemma
`lem:phantom-tight-separators-can-be-made-inactive` says that such an edge can
be replaced in the side-axis chart by the strict quarter-turned separator.
Thus the relaxed witness does not just omit angular/support data; it also
depends on a chart artifact that should disappear from a pruned active chart.

## Implication For The Proof

The remaining tilted-cycle argument has to use data absent from the relaxed
model.  The promising places are now sharply constrained:

- **contact realization**: not every relaxed edge displacement can arise from
  a pair of interior-disjoint unit squares with the specified selected side
  axis and support signs.  The first hard filter is now explicit: true
  boundary contacts must satisfy \(|t_q|\leq\ell_q\), so any edge with
  \(|t_q|>\ell_q\) is a phantom tight separator that can be made inactive by
  replacing it with the strict quarter-turned separator.  The obstruction can
  now be carried by a support-sign regular phantom-pruned chart, so the
  tilted-cycle branch may assume every positively stressed selected tilted
  edge satisfies \(|t_q|\leq\ell_q\);
- **transport choices**: if a selected normal is transported by the turning
  square, the incident torque arm contains the tangential center offset
  `\pm t_q` up to a bounded support correction; if it is transported by the
  neighbor, the arm is only a bounded fixed-normal support offset, equivalently
  a side-of-support-diagonal test at the turning square;
- **angular stationarity**: clean side transitions require isolated
  torque-arm opposition, and same-sign angular arms force outside
  compensation;
- **component coupling**: outside compensation is not disposable, because the
  component has unit horizontal exposed load and must still satisfy the
  component virtual-work identity.

So the next useful theorem should not be another scalar cycle identity.  It
should either:

1. deal with the small-side-transition branch by using contact realization or
   a global count/placement argument;
2. convert large torque-gated side transitions into constraints on transport
   choices and support offsets; or
3. show that the required outside angular compensation feeds a horizontal
   span component or another obstruction already covered by the horizontal
   analysis.

This also explains why contact-graph case analysis is unattractive: the
relaxed scalar obstruction is already feasible, so the decisive information is
not the abstract cycle shape but the local support/transport geometry at the
turning vertices.
