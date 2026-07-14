# The \(s(17)>4.6\) project: research state

Status date: 14 July 2026

## Verdict

The target is still open in this repository. There is no proof here that
seventeen interior-disjoint unit squares cannot fit in a square of side
\(4.6\), and no valid seventeen-square packing in side \(4.6\) is known.

The strongest unconditional lower bound used by the current argument is

\[
s(17)\geq
L_0:=\frac{40\sqrt2+19}{17}
=4.445208\ldots .
\]

This is Green's 2000 lower bound, recorded with the Friedman survey
attribution in s_witnesses/literature_thresholds.csv.

The main advance is an orientation-sensitive reduction. At a frozen-frame
minimum, normalized contact work forces a positive-stress route across
opposite walls with exactly three or four contact edges; in fact the total
route weight on these two lengths is at least

\[
S_3+S_4\geq
2-\frac{13\sqrt2}{10}
=0.1615223689\ldots .
\]

This gets past the known orientation-free plateau, but it does not yet
terminalize every short route.

## Authoritative files

| Role | File or command |
| --- | --- |
| Full proof-development archive | doc/s17_four_center_kite_obstruction.tex |
| Rendered archive | make s17-kite-note |
| This proof-facing state map | continuity-work/notes/s17-4p6-research-state.md |
| Dominant numerical stress-chart branch | continuity-work/notes/s17-4p6-core-stress-certificate.md |
| Exact local stress target | continuity-work/notes/s17-core-stress-proof-target.md |
| Conditional unavoidable-set checker | tools/packing_search/src/bin/certify-unavoidable.rs |
| Existing diagonal-cap replays | make verify-s17-diagonal-cap |
| Existing obstacle replay | make verify-s17-diagonal-wall-elbow |

The 200-page TeX file is an archive of proved lemmas, exact countermodels,
finite case analyses, and live reductions. It is not a linear proof and
should not be read as one. This note is the entry point for further work.

## Established theorem stack

The following statements have complete proofs in the TeX archive. Hypotheses
matter: results involving actual contact moments are explicitly marked
torque-qualified.

| Result | Precise content | Role |
| --- | --- | --- |
| Common-frame exclusion | Seventeen common-frame squares do not fit at any angle; the certificate has reserve through side \(4.6018\). See cor:kite-common-frame-all-angles and prop:kite-common-frame-side-reserve. | Proves that any survivor must use genuine frame variation. |
| Physical frozen-frame stress | Freezing the frames and minimizing the side produces a normalized LP stress supported only on physical contacts. Some positive-stress component spans opposite walls. See prop:kite-minimum-side-physical-stress. | Replaces arbitrary contact graphs by load-carrying physical contacts. |
| Work budget | The normalized contact multiplier mass satisfies \(\mathcal M\leq L-1\leq18/5\). | Global resource bound. |
| Augmented route work | Combined horizontal and vertical flow has total weight one. Endpoint wall work and contact work force a three- or four-contact route and the quantitative \(S_3+S_4\) bound above. See prop:kite-augmented-work-four-route. | Current unconditional short-route normal form. |
| Explicit obliquity, conditional on torque | For an actual-point torque-balanced stress, \(\Omega=\sum_e\lambda_e|n_{e,x}n_{e,y}|\geq0.0029802711\ldots\). See prop:kite-explicit-global-oblique-charge. | Rules out a purely coordinate-force terminal. |
| Signed transverse torque | With \(z_j-z_i=H_en_e+\tau_eJn_e\), actual moments give \(-\sum_e\lambda_e\tau_e+\sum_{i,W}\mu_{iW}\kappa_{iW}=0\), with \(|\tau_e|\leq1\) and \(|\kappa_{iW}|\leq1/2\). See prop:kite-global-signed-transverse-torque. | Retains the sign information lost by scalar work and flow. |
| Coherent-shear repair | A coherent block of contact shear and wall lever of one sign forces a quantified residual multiplier mass. See cor:kite-signed-shear-repair-cost. | Candidate charging mechanism for route families. |
| Short-route structural trichotomy, conditional on torque | A shortest three-route creates an ear or new wall load. A shortest four-route does the same unless its entire component is an isolated five-square path; in that case there is positive transverse wall load and at least one endpoint is an adjacent-wall corner carrier. See cor:kite-three-edge-route-ear-or-wall and prop:kite-short-route-structural-terminal. | Reduces the local topology to a small set of terminals. |
| Tilted first-band rigidity | An exact tilted four-square bottom row has three moving portals, at most one further square per portal below the exceptional height, and an explicit equality classification. See prop:kite-tilted-row-robust-portals through cor:kite-tilted-row-first-band-capacity. | A useful orientation-labelled local model, not yet a global count. |
| Tilted \(4\times4\) torque exclusion | In the exact tilted lattice chart every contact shear and wall lever has the same torque sign, so no nonzero actual-point stress can be supported on that chart. See cor:kite-tilted-four-by-four-signed-torque. | Explains why the efficient frozen-frame lattice is not a full-variable terminal. |

The common-frame theorem and the augmented-work route theorem are
unconditional within their stated minimization setups. The obliquity,
signed-repair, and structural-trichotomy conclusions require an
actual-point torque-balanced stress. Producing such a stress in every
relevant nonsmooth full-variable chart is still a global gap.

## Current proof-facing reduction

~~~text
hypothetical 17-packing with side at most 4.6
  |
  +-- freeze frames and minimize the container side
  |     |
  |     +-- normalized physical-contact stress
  |            |
  |            +-- augmented work: positive flow on a k=3 or k=4 route
  |
  +-- obtain compatible actual-point torque on the relevant component
        |                 (smooth charts covered; not yet universal
        |                  on nonsmooth supports)
        |
        +-- k=3
        |     +-- isolated component: impossible
        |     +-- otherwise: positive ear/cycle or additional wall load
        |
        +-- k=4
              +-- outside component: positive ear/cycle or additional wall load
              +-- isolated five-square path
                    +-- chosen bottom-top carrier pair (0,4)
                    |     +-- another path wall load: extra-wall branch
                    |     +-- only Q0,Q4 wall-loaded: candidate thrust arch
                    +-- chosen pair (0,3) or (1,4): internal wall carrier
~~~

There are therefore four live obligations:

1. Extend the existing smooth-chart torque bridge to every required
   nonsmooth support.
2. Charge the ear/cycle branch.
3. Charge the additional-wall-load branch.
4. Terminalize the isolated four-edge path, including both the
   opposite-corner and internal-wall-carrier cases.

## New candidate geometric idea: the fixed thrust crosscut

The most promising new local idea concerns the pure opposite-corner isolated
four-route. If the endpoint-fixation and topology claims below are completed,
it removes the continuous face-shear parameters which made the conditional
hitting calculation look intractable.

Consider an isolated torque-balanced component

\[
Q_0-Q_1-Q_2-Q_3-Q_4
\]

whose only wall-loaded squares are \(Q_0\), touching the left and bottom
walls, and \(Q_4\), touching the right and top walls. Let \(P_i\) be the
physical application point of the contact \(Q_{i-1}Q_i\).

- Each internal square \(Q_1,Q_2,Q_3\) is a two-force body. Force balance
  therefore makes all four contact forces have one common oriented normal
  \(n\) and one common magnitude.
- Torque balance on \(Q_i\) says that \(P_i\) and \(P_{i+1}\) have the same
  coordinate transverse to \(n\). Hence \(P_1,P_2,P_3,P_4\) lie on one
  line parallel to \(n\).
- Convexity gives
  \([P_i,P_{i+1}]\subseteq Q_i\). Consequently
  \[
  [P_1,P_4]\subseteq Q_1\cup Q_2\cup Q_3.
  \]
- The remaining endpoint claim is that, in each fixed endpoint torque chart,
  \(P_1\) and \(P_4\) are fixed by the corner squares and their endpoint
  moment equations. If so,
  \[
  B:=Q_0\cup[P_1,P_4]\cup Q_4
  \]
  is independent of every internal face-contact shear.

The proposed topological lemma is that \(B\) is a fixed
boundary-to-boundary crosscut and every additional packed square lies in one
of its two main caps. Rotated corner endpoint squares can leave tiny extra
corner pockets. The intended pocket exclusion uses the fact that every
contained unit-square center has both wall coordinates at least \(1/2\),
while the pocket-facing endpoint edge has intercepts \(\sin|\phi|\) and
\(\cos|\phi|\), and

\[
\frac12\left(\csc|\phi|+\sec|\phi|\right)>1.
\]

For endpoint charts in which the common line reaches both relevant boundary
arcs, the resulting main caps should be ordinary oriented half-planes. In
the remaining endpoint charts the checker must retain \(Q_0\) and \(Q_4\)
as obstacles as well as the middle segment.

This is a proof sketch, not yet a theorem. Endpoint fixation, the exact
crosscut/complement statement, and the pocket exclusion must be proved at
the same time as the endpoint-chart definitions, so that "fixed" and
"main cap" have unambiguous branchwise meanings.

## Working calculations and computational evidence

These items guide the next proof but are not theorem claims.

### Opposite-corner endpoint charts

A one-variable symbolic enumeration currently suggests that, up to reversal
and the position of a diagonal internal square, only four endpoint/width
charts occur in the interval \([L_0,4.6]\):

| Scratch chart | Angle or side information | Container side |
| --- | --- | ---: |
| A,N | \(\beta=\pi/4\) | \(4.474873734153\ldots\) |
| A,+ | \(\beta=0.699236451816\ldots\) | \(4.522601389519\ldots\) |
| N,N | \(\beta=\pi/4\) | \(4.535533905933\ldots\) |
| N,+ | \(\beta=0.685975953351\ldots\) | \(4.581754447860\ldots\) |

A, N, and + are scratch endpoint torque-type names, not yet public
definitions. Before promotion, the enumeration needs exact algebraic
definitions, interval-isolated roots, a proof of exhaustiveness, and an audit
of all diagonal-square placements. The next chart found by the enumeration
has side \(4.614153\ldots>4.6\).

### Conditional cap transversals

Historical scratch runs reported strict eleven-point conditional
transversals for four zero-shear representatives:

| Scratch chart | Reported interval boxes |
| --- | ---: |
| A,+ | \(33973\) |
| N,+ | \(13187\) |
| A,N | \(11171\) |
| N,N | \(6539\) |

These are not currently replayable certificates. In particular, the A,+
input and certificate recorded inconsistent obstacle-perturbation radii
\(0.005\) and \(10^{-12}\). They were deliberately not committed:

- They certify only representative slices, not the whole endpoint family.
- The proposed fixed-crosscut lemma gives a cleaner shear-independent domain.
- Any final artifact must include an exact, directed-rounding bridge from
  algebraic chart data to the decimal half-plane supplied to the checker.

The unavoidable-set checker now accepts the all-or-none command-line triple

~~~text
--halfplane-nx nx --halfplane-ny ny --halfplane-min d
~~~

and uses the exact orientation-dependent square support. This is a workbench
capability, not itself a packing theorem.

### Numerical near-miss branch

The exact signed stress certificate for the dominant numerical near-miss
remains valid and useful locally. It excludes one structured fifteen-square
core chart, not all possible packings. The missing global chart-entry
argument is recorded separately in
continuity-work/notes/s17-4p6-core-stress-certificate.md.

## Countermodels and retired approaches

These are genuine warnings. They should not be restarted without a new
ingredient that directly addresses the stated failure.

| Approach | Why it stops |
| --- | --- |
| Orientation-free unavoidable points | Existing computations plateau near side \(4.37\). The supplied 17-point pattern at \(4.37\) is already unavoidable and has the expected sheared four-column structure. No current orientation-free relaxation supplies a route from this plateau to \(4.6\). |
| Generic branch-and-bound over placements | The parallel solver has stalled near \(4.416\). More refinement of the same relaxation is not the planned route. |
| Scalar work, route length, and obliquity alone | The abstract assignment \(\mathcal M=3\), \(S_4=1\), \(\Omega=1/2\) satisfies all current scalar conclusions. Signed geometry or incidence is essential. See rem:kite-scalar-charge-countermodel. |
| Frozen-frame force/work without actual torque | Exact alternating-frame paths satisfy force balance and the work identity but fail physical moment balance. Torque is not optional. |
| Eliminating every isolated four-route by force and torque alone | False. A genuine torque-balanced opposite-corner five-square thrust arch occurs at side \(4.5226013895\ldots\). It must be used as a geometric barrier, not ruled out locally. |
| Pure tilted-layer recursion | A tilted first row followed by three axis-parallel rows gives sixteen squares while leaving the first portal band empty. A generic layer count is one square short; it would need a new thirteen-square upper-cap theorem. |
| Exact tilted \(4\times4\) lattice as a terminal | It is a valid sixteen-packing but its stress has one-signed torque and cannot be a full-variable equilibrium. This is a diagnostic, not a contradiction to packing. |
| Center-only Delaunay/area forcing | Exact parity-lattice and flattened-staircase examples let low-area ascent discharge to the hull. A contact-stress incidence theorem is missing. |
| Earlier asymmetric \(P_5\) algebra | Discarded: its closure equation had the wrong sign. The correct relation is \(PT=dN+p_4\), so the claimed upper bound does not follow. No version of that argument is retained in the archive. |
| Five-route contact-work rigidity as the main branch | Valid but superseded for existence by augmented endpoint work, which directly forces a three- or four-route. Keep it only as a diagnostic if a five-route reappears in a conditioned subproblem. |

The common-frame proof is complete, but promotion from "all frames equal" to
arbitrary independent frames is also not available. It should be used as a
rigid equality terminal, not as an orientation-free relaxation.

## Prioritized next steps

### 1. Formalize and classify the proposed fixed-crosscut terminal

First prove endpoint fixation and the exact opposite-corner
crosscut/complement proposition. Then define the endpoint torque types
algebraically, make the one-variable enumeration reproducible, prove that
the four chart values above are exhaustive in \([L_0,4.6]\), and include
every internal diagonal placement. This is the cleanest genuinely new
mathematical route.

### 2. Certify both caps uniformly

For each exact chart, derive unnormalised algebraic line coefficients and
directed decimal inclusions. Use the arbitrary-half-plane checker, with
endpoint and any required diagonal squares as obstacles, to prove that the
two caps together admit at most eleven outsiders. Five arch squares plus at
most eleven outsiders would give the desired cap of sixteen for this branch.

A successful result is not just a JSON file: commit the input, certificate,
exact chart-to-decimal inclusion proof, and a deterministic replay target.

### 3. Handle the other isolated carrier pairs

The transverse carrier pairs \((0,3)\) and \((1,4)\) put a wall load on an
internal path square. Determine whether they:

- Create a shorter transverse route.
- Force a brace or positive ear.
- Admit their own fixed crosscut.
- Carry enough signed wall torque to pay directly through the repair
  inequality.

### 4. Establish the global torque bridge

Make precise when a full-variable minimum supplies one stress that is both:

- The normalized route-carrying stress used by augmented work.
- Balanced at common physical contact points.

The existing smooth KKT and singly-overbraced Hoffman arguments cover
important strata, not all possible nonsmooth supports. A simultaneous
lexicographic minimizer/full-rank active-row lemma is a promising route, but
is not yet established.

### 5. Charge ears and extra wall load

Use the quantitative mass
\(S_3+S_4\geq0.161522\ldots\), the signed torque identity, and
capacity-safe route allocations. Any summation must avoid reusing one
endpoint equilibrium fan for several route atoms. The likely finite escapes
are:

- Signed route turn.
- Extra bottom/top or left/right wall discharge.
- A short connector route.
- Cross-route recombination.

### 6. Revisit tilted caps only after the short-route tree

A thirteen-square theorem for the upper sawtooth region would make the
tilted-row portal result global, but the present generic count reaches only
sixteen. This is lower priority than the fixed-crosscut terminal.

## Promotion and cleanup rules

- **Established theorem:** numbered in the TeX archive, all hypotheses
  explicit, exact proof present, make s17-kite-note clean, and new pages
  visually inspected.
- **Computational certificate:** committed input and output, interval or exact
  verifier, deterministic replay command, and a prose lemma connecting the
  certificate domain to the geometry. A scratch optimizer result is not a
  certificate.
- **Working calculation:** kept in this note or a focused companion note and
  explicitly labelled as unproved.
- **Countermodel/dead end:** kept in the table above or as a concise archive
  remark; failed derivations themselves should not remain in the proof line.
- **Atlas:** none of this belongs in routine atlas closure. Only a separately
  verified source update may eventually change persisted bounds.

## Validation commands

From the repository root:

~~~bash
make s17-kite-note
rg -n "LaTeX Warning|Undefined control|Overfull|Underfull|multiply defined" \
  build/s17_four_center_kite_obstruction.log

rustfmt --edition 2021 --check \
  tools/packing_search/src/bin/certify-unavoidable.rs
cargo test --release --package square-packing-tools \
  --bin certify-unavoidable
.venv/bin/python -m pytest -q tests/test_unavoidable_cert_readers.py

make verify-s17-diagonal-cap
make verify-s17-diagonal-wall-elbow
~~~

A quick equivalence replay for the general half-plane option is:

~~~bash
target/release/certify-unavoidable \
  s_witnesses/unavoidable_inputs/s17-diagonal-cap-one-point.json \
  --halfplane-nx -1 --halfplane-ny 1 --halfplane-min 1.9 \
  --coverage-half-width 0.49 \
  --max-nodes 10000000 --max-depth 80
~~~

The proof is complete only when every branch in the reduction tree is
terminalized and the actual-torque bridge is universal. A stronger local
certificate, by itself, is not \(s(17)>4.6\).
