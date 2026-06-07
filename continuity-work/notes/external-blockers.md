# External Blockers

This note isolates the part of the all-horizontal branch that is not covered
by the same-component cross-path local model.  The goal is to avoid treating an
external blocker as the start of a new contact atlas.  It should instead be a
first-blocker or minimality problem.

## Source Reduction

The branch-free corridor residual is summarized by
`cor:branch-free-corridor-residual-trichotomy`.  For a branch-free monotone
flow corridor

```text
r_0 -> r_1 -> ... -> r_m
```

in a renormalized all-horizontal component, at least one of four alternatives
holds:

1. an endpoint blocker touches `Q_{r_0}` or `Q_{r_m}`;
2. an off-path contact component spans the two exposed sides;
3. an internal blocker `Q_s` touches some `Q_{r_q}` and `s` is outside the
   all-horizontal stress component;
4. an internal blocker lies on an edge-disjoint monotone path in the same
   all-horizontal stress component.

The fourth alternative is now localized by
`cor:same-component-residuals-have-six-vertex-local-models` and
`cor:six-vertex-residual-models-one-horizontal-window`; see
`cross-path-local-models.md`.  This note concerns the second and third
alternatives.

## External Internal Blocker

Assume the endpoint blocker and off-path spanning alternatives are excluded,
but the external-blocker alternative remains.  Then there is an internal
corridor vertex `r_q` and a square `Q_s` outside the all-horizontal stress
component such that

```text
Q_s meets Q_{r_q},
0 < q < m.
```

The blocker lies in some contact component `D` of the off-corridor packing.
Since the off-path spanning alternative is excluded, `D` does not meet both
exposed sides of the whole packing.  Thus `D` is one-sided or interior:

- `D` meets the left exposed side but not the right;
- `D` meets the right exposed side but not the left;
- `D` meets neither exposed side.

This is the useful replacement for a local atlas.  During the corridor
projection-chain squeeze, the component `D` should be translated as a rigid
body using the same inward rule as in
`cor:isolated-spanning-path-squeeze-promotes`: left-side components move
right, right-side components move left, and interior components initially stay
put.  The immediate subtlety is that an external blocker is already tangent to
the corridor at time zero.  Thus the first task is not to look for a first new
contact; it is to decide whether the existing corridor--external contacts can
be opened to first order by the corridor squeeze plus allowed component
translations.

## Zero-Time Blocker Test

Fix the local corridor squeeze as a path of moving corridor squares
`Q_{r_i}(t)`, with center velocities `V_{r_i}` and angular velocities
`omega_{r_i}` at `t=0`.  For each off-corridor contact component `D`, allow a
horizontal translation velocity

```text
u_D e_x.
```

The exposed-side status imposes only sign restrictions:

```text
D meets left only:   u_D >= 0,
D meets right only:  u_D <= 0,
D interior:          u_D free.
```

For every active external blocker contact between an internal corridor square
`Q_{r_q}` and a square `Q_s` in `D`, choose a smooth side-axis margin in a
compatible support-sign chart.  Its right derivative has the form

```text
M'_{q,s}(0+) = A_{q,s} + u_D (e_x . n_{q,s}),
```

where `A_{q,s}` is determined by the chosen corridor squeeze, the selected
axis transport, and the fixed geometry of `Q_s`; the blocker component is only
translated, so its own angular terms vanish.  The zero-time blocker test is
the finite linear feasibility problem

```text
M'_{q,s}(0+) > 0     for every current corridor--external blocker,
u_D >= 0            for left-only components,
u_D <= 0            for right-only components.
```

If this system is feasible, the current external blocker contacts open for
small positive time.  Then the ordinary compactness argument applies: all
previously separated pairs remain separated until a first new contact time.
In a support-sign-regular chart, support-sign inequalities do not need to
drive the zero-time test.  It is enough for the corridor/component motion to
strictly open the real blocker margins while keeping support signs weakly
feasible; `lem:support-sign-regularity-strictifies-finite-clearance-paths`
then perturbs the path to an honest local squeeze.

If this system is infeasible, Farkas gives a nonnegative dual certificate
supported only on current external blocker contacts and the one-sided
translation inequalities.  This is the external-blocker analogue of the
rotating-squeeze dual certificates: it is a stress-like obstruction coupling
the corridor squeeze to one-sided contact components.  This dual object is
probably the right thing to analyze before any local contact classification.

This linear alternative is now stated in TeX as
`prop:zero-time-blocker-translation-alternative`, with the branch-free
corridor application in `cor:external-blockers-zero-time-dual-obstruction`.
The useful linear refinement is
`prop:minimal-zero-time-blocker-duals-one-component`: a support-minimal
zero-time dual certificate is supported on blocker contacts incident to one
off-corridor contact component.  Thus the clean external branch does not have
to analyze several external components simultaneously.  It can first study a
single left-only, right-only, or interior component satisfying
`cor:one-component-zero-time-blocker-obstruction`.  The next linear
compression is also TeX-level:
`prop:one-component-blocker-duals-three-contact-support` and
`cor:external-blocker-duals-three-contact-core` show that this one-component
certificate can be chosen on at most three current blocker contacts.  The
sharper refinement is `prop:three-contact-blocker-cores-balanced` and
`cor:external-blocker-cores-two-contact-or-balanced`: either two contacts
already carry the dual, or the three-contact core is a positive balanced
circuit with total \((A_b,c_b)\)-sum equal to \((0,0)\).  The two-contact
case is also scalar-classified by `prop:two-contact-blocker-cores-mixed`:
unless a single contact already carries the dual, an interior component uses
opposite \(c\)-signs, a left-only component pairs a nonpositive-work
positive-\(c\) contact with a positive-work negative-\(c\) contact, and a
right-only component has the reversed \(c\)-signs.
The packaged endpoint is `cor:external-blocker-core-trichotomy`: after the
clean zero-time test fails, the remaining core is exactly one-contact,
mixed-two-contact, or balanced-three-contact.
The coefficient signs are now geometric rather than abstract:
`lem:external-translation-coefficients-normal-components` identifies
`c_b` with the horizontal component of the side-axis normal oriented from the
corridor square toward the off-corridor component, and
`cor:external-blocker-cores-normal-coordinates` rewrites the trichotomy in the
`(A_b, (n_b)_x)` plane.
The remaining coefficient is also explicit:
`lem:external-blocker-corridor-work-formula` expresses `A_b` as selected
center work plus the selected square's angular margin derivative.  If the
blocker normal is fixed by the off-corridor square, then
`A_b = -V_r . n_b + omega_r rho_r(n_b) . J n_b`; if the blocker normal is
transported with the selected corridor square, then
`A_b = -V_r . n_b + omega_r (P_s - P_r - rho_s(n_b)) . J n_b`.

The promotion step is also now TeX-level:
`prop:opened-external-blockers-promote-corridor-squeeze` says that, once the
current external contacts open to first order, a small corridor squeeze plus
component translations gives a left squeeze; consequently
`cor:clean-external-residuals-need-zero-time-dual-obstruction` says the clean
external branch of an inactive minimizer must carry the one-component
zero-time dual certificate, with at most three blocker contacts after the
Caratheodory compression, and with any genuine three-contact core balanced.
Equivalently, it carries one of the three explicit scalar cores in
`cor:external-blocker-core-trichotomy`, or one of the corresponding
normal-direction cores in `cor:external-blocker-cores-normal-coordinates`.

Useful target:

> In the branch-free corridor residual, infeasibility of the zero-time blocker
> test either forces an off-path spanning contact component or produces a
> smaller horizontal-load obstruction carried by one contact, by a mixed
> two-contact pair with one external contact component, or by a balanced
> three-contact circuit.

## First-Blocker Formulation

After the zero-time blocker test succeeds, the clean target is:

> Start the monotone projection-chain squeeze of the branch-free corridor and
> translate every off-corridor contact component inward according to its
> exposed-side status.  Let `t_0` be the first time at which a previously
> disjoint pair of closed squares becomes tangent.  If `t_0=0`, the original
> obstruction is already an active blocker.  If `t_0>0`, then the new contact
> either joins two off-corridor components into a larger one-sided component,
> joins the corridor to an off-corridor component, or creates an off-path
> component spanning both exposed sides.

The point is that each positive-time outcome is recursive:

- joining two off-corridor components reduces the number of off-corridor
  contact components available for a minimal counterexample;
- joining the corridor to an off-corridor component gives a new explicit
  path attachment, now with a known first-contact margin;
- creating an off-path spanning component sends the argument to the
  off-path-spanning branch.

The zero-time obstruction and positive-time recursion suggest choosing a
counterexample minimal in the tuple

```text
(number of off-corridor contact components,
 rank/size of the zero-time blocker dual certificate,
 number of external internal blocker contacts,
 total vertices outside the selected all-horizontal component).
```

The exact tuple may need adjustment, but it should measure contact components,
linear blocker certificates, and residual contacts, not contact graphs.

## Off-Path Spanning Component

The off-path spanning alternative is not local.  It says that after removing
the selected corridor path, some contact component `D` of the remaining
squares still meets both exposed sides.

The likely theorem is:

> In a minimal all-horizontal obstruction, a blocking off-path spanning
> component carries its own horizontal stress certificate after restriction,
> or it can be moved inward simultaneously with the corridor squeeze.

This would turn the off-path spanning branch into recursion on a smaller
spanning structure.  It is close in spirit to the component virtual-work
identity `cor:normalized-span-stress-spanning-component`, but differs in an
important way: `D` is a contact component of the packing, not necessarily a
stress-support component.

Useful questions:

- Does `D` contain a full left-to-right stress-support component after running
  the inactive-minimizer KKT argument with the selected corridor vertices
  frozen or removed?
- If not, can `D` be translated inward as a rigid contact component while the
  corridor is squeezed?
- If several off-path components span, can one select a minimal spanning
  component whose exterior contacts are all one-sided first blockers?
- Can the first-discontinuity collar condition force the off-path spanning
  component to realize exactly `k-1` capacity just to the left of the wall?

## Immediate Proof Target

The next statement worth trying in TeX is a zero-time blocker lemma, followed
by a first-blocker lemma.  The zero-time statement should be:

> Under the branch-free corridor hypotheses, if an external internal blocker
> is the only residual obstruction and no off-path component spans, then
> either the zero-time blocker test is feasible, or its Farkas dual is a
> smaller stress-like obstruction supported on external contact components.

The feasible zero-time branch is now handled by
`prop:opened-external-blockers-promote-corridor-squeeze`.  The infeasible
zero-time branch is localized to one off-corridor component by
`prop:minimal-zero-time-blocker-duals-one-component` and
`cor:one-component-zero-time-blocker-obstruction`, then compressed to at most
three blocker contacts by
`prop:one-component-blocker-duals-three-contact-support` and
`cor:external-blocker-duals-three-contact-core`, and finally split by
`prop:three-contact-blocker-cores-balanced` and
`cor:external-blocker-cores-two-contact-or-balanced`.  The next local question
is therefore geometric and can now cite
`cor:external-blocker-cores-normal-coordinates`: can a single
left-only/right-only/interior contact component carry one of those three
normal-direction cores without either spanning off-path or admitting an inward
translation/squeeze?  In concrete terms, a one-contact core needs a
nonpositive corridor-work contact whose normal points the wrong way for the
component's allowed inward translation; a two-contact core needs one such
work-nonpositive normal and a compensating opposite normal; and a genuine
three-contact core is a positive balanced circuit in the
`(A_b, (n_b)_x)` plane.
The next geometric attack should use the explicit `A_b` formula to eliminate
bad-normal one-contact candidates and determinant-gated mixed pairs, leaving
only balanced three-contact circuits.
This first reduction is now isolated in
`def:one-contact-compatible-external-blockers`,
`cor:one-contact-external-cores-explicit`, and
`cor:no-bad-normal-work-no-one-contact-core`: after substituting the normal
and corridor-work formulas, a one-contact core is exactly a bad-normal contact
whose selected-square work is nonpositive.  If the chosen corridor squeeze
makes all such bad-normal work positive, the clean external branch is forced
into the mixed two-contact or balanced three-contact alternatives.
The mixed two-contact branch now has the analogous determinant filter in
`def:mixed-pair-determinant`,
`prop:mixed-two-contact-cores-determinant-gate`, and
`cor:no-determinant-gate-no-mixed-two-contact-core`: for opposite-normal
contacts \(b_+,b_-\), with \((n_{b_+})_x>0>(n_{b_-})_x\), the gate is
`Delta = (n_{b_+})_x A_{b_-} - (n_{b_-})_x A_{b_+} <= 0`, together with the
side-specific work signs.  If no such pair exists, the external branch is
forced to the balanced three-contact circuit.
The balanced branch is now also a finite determinant test:
`def:balanced-triple-determinants`,
`prop:genuine-balanced-triples-determinant-sign`, and
`cor:balanced-external-cores-determinant-triples` say that a genuine balanced
triple has the three cyclic determinants all nonzero with one common sign.
If a balanced triple is collinear instead, or fails this test, then it hides a
two-contact zero-sum subcertificate.
The packaged endpoint is `cor:finite-external-core-checklist`: in the clean
external branch, one of exactly three finite normal-work patterns must occur:
a one-contact bad-normal candidate, a determinant-gated opposite-normal pair,
or a genuine balanced determinant triple.
The contrapositive is `cor:external-core-free-corridors-have-another-residual`:
if no off-corridor component has one of those three patterns, then an inactive
branch-free corridor must leave the clean external branch through an endpoint
blocker, an off-path spanning component, or a same-component cross-path
blocker.

A remaining positive-time statement may still be useful in less clean
branches:

> The corridor squeeze plus allowed component translations has a first new
> contact.  That first contact either reduces the number of off-corridor
> components in a minimal counterexample or creates one of the already named
> residual alternatives.

This would not finish the horizontal branch, but it would move the external
blocker case into a linear-dual/minimal-recursion framework and keep it
separate from the finite same-component local model.
