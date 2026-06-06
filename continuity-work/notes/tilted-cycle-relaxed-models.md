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

## Implication For The Proof

The remaining tilted-cycle argument has to use data absent from the relaxed
model.  The promising places are now sharply constrained:

- **contact realization**: not every relaxed edge displacement can arise from
  a pair of interior-disjoint unit squares with the specified selected side
  axis and support signs;
- **transport choices**: if a selected normal is transported by the turning
  square, the incident torque arm contains the tangential center offset
  `\pm t_q` up to a bounded support correction; if it is transported by the
  neighbor, the arm is only a bounded fixed-normal support offset;
- **angular stationarity**: clean side transitions require isolated
  torque-arm opposition, and same-sign angular arms force outside
  compensation;
- **component coupling**: outside compensation is not disposable, because the
  component has unit horizontal exposed load and must still satisfy the
  component virtual-work identity.

So the next useful theorem should not be another scalar cycle identity.  It
should either:

1. convert torque-gated side transitions into a constraint on transport
   choices and support offsets, or
2. show that the required outside angular compensation feeds a horizontal
   span component or another obstruction already covered by the horizontal
   analysis.

This also explains why contact-graph case analysis is unattractive: the
relaxed scalar obstruction is already feasible, so the decisive information is
not the abstract cycle shape but the local support/transport geometry at the
turning vertices.
