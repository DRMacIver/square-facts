# Stress Component Invariants

This note records the component-level consequences of the span-stress
virtual-work identity.  These are useful because they reduce the remaining
tilted-cycle and horizontal-span branches to connected stress supports.

## Formal Invariants

Let \(C\) be a connected component of the positive stress-support graph in a
normalized span stress.  The same statements apply to a positive-load singular
stress after dividing by its exposed-load total.  Write

```tex
\lambda_C = \sum_{r \in C \cap L} \alpha_r
```

for its left exposed load.  The cut-balance equation gives the same value on
the right exposed side.  The component virtual-work identity is

```tex
\lambda_C w =
  \sum_{e \in E(C)} \mu_e (h_i(n_e) + h_j(n_e)).
```

Consequences:

- a positive-width component containing any stressed edge has
  `\lambda_C > 0`;
- every nontrivial positive-stress component meets both exposed sides;
- after dividing all component multipliers by `\lambda_C`, the component is a
  unit-load normalized force-balance system on its own vertices;
- tilted cycles cannot live in load-free components;
- positive-load singular stresses have the same connected-component
  reduction after normalization.

The TeX labels are `cor:normalized-span-stress-spanning-component` and
`cor:nontrivial-span-stress-components-renormalize`; positive-load singular
stresses inherit them through
`cor:singular-stress-positive-load-reduces-to-span-stress`.

## Use In The Remaining Branches

Tilted-cycle branch:

- it is enough to study a connected stress component with unit exposed load;
- any tilted cycle belongs to such a component, not to a disposable internal
  self-stress;
- the component still has to transport one unit of horizontal load across the
  full center width while its tilted part carries vertical circulation.

Horizontal-span branch:

- disconnected horizontal stress supports split into independent unit-load
  components after renormalization;
- tree reductions can focus on one connected component without tracking
  unrelated stressed components;
- a cyclic horizontal core should be decomposed into a unit-load path part and
  any residual horizontal circulation, if such a decomposition exists.

## Next Targets

1. Prove a connected tilted component either has a horizontal cut-flux
   left-to-right subpath or admits a width-decreasing angular perturbation.
2. Prove a connected all-horizontal component decomposes into source-to-sink
   paths plus load-free horizontal cycles, then rule out or absorb the
   load-free cycles using the component virtual-work identity.
3. Revisit single-source tree spans with the stronger permission to discard
   unrelated components after renormalizing the chosen component.
