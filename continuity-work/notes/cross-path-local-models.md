# Cross-Path Local Models

This note isolates the finite local geometry left by the same-component
branch-free horizontal residual.  The goal is to keep the next proof step from
turning back into an unbounded path-coupling or contact-graph search.

## Source Reduction

The current reduction chain is:

- `cor:same-component-residuals-cross-path-contacts`;
- `cor:cross-path-residuals-have-bounded-interaction-blocks`;
- `cor:cross-path-residuals-are-bounded-local-couplings`;
- `cor:same-component-residuals-have-six-vertex-local-models`;
- `cor:six-vertex-residual-models-one-horizontal-window`.

After excluding endpoint blockers, off-path spanning components, and external
internal blockers, the remaining residual is:

- a branch-free corridor path `P_t`;
- an internal corridor vertex `r = r_q`;
- another decomposed monotone path `P_u` in the same all-horizontal stress
  component, edge-disjoint from the corridor;
- an unstressed cross-contact between `Q_r` and a vertex of `P_u`;
- all vertices of `P_u` that can meet `Q_r` lie in a consecutive block of at
  most three vertices.

Adding the two adjacent corridor vertices gives a local model with at most
six vertices and at most four positive-flow path edges, all contained in the
horizontal window

```tex
[x_r-\sqrt2, x_r+\sqrt2].
```

## Normalized Coordinates

Translate so that

```tex
x_r = 0.
```

Write

```tex
c = 1/2 + 1/\sqrt2.
```

The corridor triple has vertices

```text
a_- = r_{q-1},  a_0 = r_q,  a_+ = r_{q+1},
```

with horizontal increments

```tex
1 \leq x_{a_0}-x_{a_-} \leq c,
\qquad
1 \leq x_{a_+}-x_{a_0} \leq c.
```

The blocker block has the form

```text
b_0, b_1, ..., b_d,     d in {0,1,2},
```

with

```tex
1 \leq x_{b_{\ell+1}}-x_{b_\ell}\leq c
\quad(0\leq \ell<d),
```

and every `b_l` lies in `[-sqrt(2), sqrt(2)]`.  At least one `b_l` has a
closed-square contact with `a_0`, and every `b_l` whose square contacts `a_0`
is represented in this block.

The cross-contact is not a stressed edge of the all-horizontal component.
The path edges inside the two displayed subpaths are stressed, horizontal,
projection-touching edges.

## Port Data

The local model is not a closed subcomponent.  It has ports to the rest of the
two monotone paths.

The corridor ports are the two stressed edges adjacent to `a_-` and `a_+`
outside the triple, unless `a_-` or `a_+` is a load/branch endpoint of the
branch-free corridor under consideration.  In the branch-free residual setup,
these ports carry the same corridor flow through the degree-two load-free
interior.

The blocker block has up to two path ports:

- an incoming edge into `b_0` from the left if `b_0` is not the first vertex of
  `P_u`;
- an outgoing edge from `b_d` to the right if `b_d` is not the last vertex of
  `P_u`.

When `d=0`, the single blocker vertex may have both ports outside the local
window.  This is important: the finite local obstruction is not just a small
contact graph.  It is a small contact graph with two monotone-flow path ports.

## Finite Branches

The bounded model leaves only the following finite topological shapes before
actual square-contact geometry is considered.

1. **Single blocker vertex (`d=0`).**  One square on `P_u` contacts `a_0`.
   Both positive-flow path edges of `P_u`, if present, leave the local window
   through ports.  A proof here should show that the corridor squeeze can be
   coordinated with a small translation/rotation of the single blocker square,
   unless a port immediately creates a smaller path-coupling event.

2. **Two blocker vertices (`d=1`).**  One stressed edge of `P_u` is visible in
   the window.  The contact with `a_0` can involve the left blocker, the right
   blocker, or both.  A useful squeeze should treat the visible blocker edge as
   a one-edge projection-touching chain with two external ports.

3. **Three blocker vertices (`d=2`).**  Two stressed edges of `P_u` are
   visible.  Since both endpoint vertices remain in a window of length
   `2 sqrt(2)` while their horizontal separation is at least `2`, this branch
   has little horizontal slack.  If this branch survives, it should force a
   nearly extremal placement of the blocker block in the window.

4. **Multiple contacts with `a_0`.**  The set of vertices in the blocker block
   contacting `a_0` may have size one, two, or three.  The block already
   contains all such contacts, so this is a finite local contact set rather
   than an unbounded path interaction.

## Proof Target

The desired local theorem should be stated with ports, not as an isolated
six-square packing theorem:

> In a window-local two-path model satisfying the projection-touching path
> equations above, an unstressed contact from `a_0` to the blocker block either
> admits a simultaneous local squeeze of the corridor and blocker block
> compatible with the monotone-flow ports, or it forces a new event at one of
> the ports: endpoint blocker, off-path spanning component, true flow branch,
> or a smaller same-component local model.

This formulation is deliberately recursive.  It matches the global proof
strategy better than trying to classify all six-square contact pictures.

## Computation Target

If this branch is attacked computationally, the search object should be the
window-local model with symbolic inequalities:

- `d in {0,1,2}`;
- support radii `h_v in [1/2, 1/sqrt(2)]`;
- path equations `x_{next}-x_v = h_v + h_next`;
- square-contact inequalities between represented squares;
- at least one unstressed contact between `a_0` and the blocker block;
- port variables recording the left and right continuation constraints.

The useful output would not be a catalogue of full packings.  It would be a
short list of local ported motifs that are unsqueezable under the simultaneous
path squeeze, together with the active equations responsible for failure.
