# Improving the lower bound on \(s(17)\): consolidated research state

Status date: 16 July 2026

## Current target and status

Put

\[
 L_0:=\frac{40\sqrt2+19}{17}=4.445208382054341\ldots,
 \qquad
 \delta:=\frac{19}{5000}.
\]

The promoted theorem is the explicit bound

\[
 \boxed{s(17)>L_0+\delta
 =4.449008382054341291\ldots}.              \tag{1}
\]

This is a genuinely numerical improvement, not merely the assertion that
the published endpoint inequality is strict.  The geometry and finite ledger
are evaluated at the chosen side \(L_0+19/5000\); compact attainment is used
only in the final step, to turn exclusion at that side into the strict sign
in (1).

**Theorem status.**  The full aggregate replay passes.  It pins twelve
certificate manifests to the exact target, checks 18 classification faces
and 6 defects, 25 tube cases, 25 carrier types and 10,339 carrier sets, and 4
top-channel cases.  Its 468,685 finite rows split as
\(263{,}483+102{,}601+102{,}601\); there are zero failures, minimum reserve
zero, and minimum Farkas margin \(3.04383212435\times10^{-12}\).  The ledger
forces \(U+R\ge E\), contradicting (3), and attainment makes the displayed
bound strict.  Thus (1) is now a promoted repository theorem.  It supersedes
the previous concrete bound

\[
 s(17)>L_0+\frac{7}{2000}
      =4.448708382054341291\ldots .          \tag{2}
\]

[Friedman's 2009 survey](https://doi.org/10.37236/28) records the published
non-strict bound \(s(17)\ge L_0\), attributed to T. Green (2000, private
communication).  The promoted theorem (1) is therefore a strict, explicit
improvement on the published value.

## Established theory

### Defect bookkeeping

Fix the sixteen points of the Green scaffold.  For a hypothetical packing of
seventeen unit squares, let \(h(S)\) be the number of scaffold points in the
interior of \(S\), and put

\[
 E=\#\{S:h(S)=0\},\qquad
 U=16-\sum_S h(S),\qquad
 R=\sum_{h(S)\ge1}(h(S)-1).
\]

Interior disjointness makes the point incidences disjoint, so exact counting
gives

\[
 E=U+R+1.                                   \tag{3}
\]

A scaffold point is *lost* when it is unused or its owner square contains at
least two scaffold points.  A point which is not lost therefore has a unique
singleton owner.  If \(B\) is a forced lost-point set and \(\Gamma\) contains
a possible co-hit edge for every multi-point owner, the matching refinement
gives

\[
 U+R\ge |B|-\nu(\Gamma[B]).                 \tag{4}
\]

The computational part of the proof is an exact finite verification that
the right side of (4) is at least \(E\) in every admissible case.  This
contradicts (3).

### The deformed Green scaffold

The sixteen-point scaffold is deformed on its unit-circle constraint rather
than held fixed in a larger container.  With

\[
 w_0=\frac{6\sqrt2-15}{17},\quad
 w=w_0+\delta,\quad p=\sqrt{2-w^2},\quad
 u=\frac{p+w}{2},\quad t=\frac{p-w}{2},
\]

one has \(t^2+u^2=1\), and the horizontal span is exactly
\(L_0+\delta\).  The bottom and side fences remain tight.  Only the top fence
acquires slack

\[
 \eta=\delta+3(t_0-t),\qquad
 t_0=\frac{12+2\sqrt2}{17},qquad
 2\delta<\eta<4\delta.
\]

At \(\delta=19/5000\), exact boundary analysis preserves

- the eighteen-face triangulation;
- all seventeen unit mesh edges;
- the same six defect edges and twenty-five conservative tube cases; and
- the 10,339-set conservative carrier forest enumeration.

Every empty packed square is therefore an old defect tube, an old carrier,
or one of the two closed top channels \(T12,T13\).  The exact monotone angular
cost proves that every feasible channel has reduced-orientation radius less
than \(47/200\); the global packages and endpoint certificate A use this same
shared radius.

The key replacement for the earlier coarse quadratic angle bound is exact.
Writing \(x=r^2\), the channel's angular cost is

\[
 A(x)=\sqrt{2-x}+\frac{x}{2}-\sqrt2,
 \qquad
 A'(x)=\frac{\sqrt{2-x}-1}{2\sqrt{2-x}}>0
 \quad(0\le x<1).
\]

At the promoted endpoint, the true cutoff is
\(0.234294236963629\ldots<47/200\), and
\(A((47/200)^2)-\eta=4.68587231409\times10^{-5}>0\).  Thus the radius cover
is an exact monotonicity argument rather than the orientation-free relaxation
which failed numerically at this rung.

### Endpoint and quantitative results already independent of the new stack

The exact endpoint charge argument excludes a packing at side \(L_0\).
Compact attainment already implies \(s(17)>L_0\).  A separate effective
semialgebraic extraction even supplies an explicit, though microscopic,
increment:

\[
 E_*:=2069535262282956258118913926535983,
\]

\[
 s(17)\ge\frac{19+\sqrt{3200+2^{-E_*}}}{17}
       >L_0+2^{-(E_*+11)}.
\]

These arguments are useful independent checks, but the deformed scaffold is
what yields the much larger explicit increments (2) and now (1).  The still
earlier promoted increment \(481/250000\) remains valid but is no longer the
immediate predecessor.

## Live certificate architecture at \(\delta=19/5000\)

The proof is orientation-sensitive throughout.  It does not pass through an
orientation-free unavoidable-set relaxation.

### Global packages retained from the previous theorem

The following parts have been extended or rechecked at the new target.

| Package | Exact role |
| --- | --- |
| Boundary classification and carrier graph | Reduce every empty square to an old carrier, one of the six tubes, or \(T12/T13\), and retain the 10,339 conservative carrier sets. |
| Same and adjacent tubes | Prevent two empty squares from selecting the same defect, or incompatible adjacent defects. |
| Retained outer package | Keep \(L0\Rightarrow p_1\), \(R2\Rightarrow p_{14}\), and the closed doubleton exclusions for \((p_1,p_2)\) with \(L0\), and \((p_{13},p_{14})\) with \(R2\). |
| Disjunctive outer replacement | Prove \(R0\Rightarrow(p_2\text{ lost})\lor(p_1\text{ lost})\), with the inverted \(L2\) clause. |
| Two-tube repairs | Prove \(L0+R0\Rightarrow p_2\) unused and \(L2+R2\Rightarrow p_{13}\) unused. |
| Upper-middle package | Retain \(L1\Rightarrow(p_9\lor p_{12})\) lost and \(R1\Rightarrow(p_6\lor p_3)\) lost. |
| Channel--tube separation | Retain \(T13\perp R2\) and \(T12\perp L2\). |
| \(T13\) endpoint loss | Prove \(T13\Rightarrow p_{14}\) lost. |
| Conditional \(L2+T13\) repair | Prove \(L2+T13\Rightarrow p_{13}\) unused, replacing the obsolete unconditional extra \(T13\Rightarrow p_{13}\) loss. |
| Conditional \(L1+T12\) co-hit exclusion | Delete the co-hit edge \((p_9,p_{13})\) when both \(L1\) and \(T12\) are selected. |

The corrected v3 \(L2+T13\) certificate is pinned to the theorem target
\(\delta=19/5000\) and channel radius \(47/200\).  It closes 512 SAT
branches in 95,314 nodes: 46,998 accepted leaves, 915 pruned leaves, 47,401
binary splits, and maximum depth 24.  Its minimum strict margin is
\(7.15873489911\times10^{-5}\), and its file SHA-256 is
`bd1ed29780c9e44e9b4215a9c1043666a79bc3bc41bccc76747b1c962b6604ca`.

### The new \(T12\) escape repair

The old unconditional implication \(T12\Rightarrow p_{13}\) lost is false
at the new target.  It is replaced by three correlated pieces.

1. **Endpoint disjunction A.**  Exact interval--Farkas replay proves

   \[
   T12\Longrightarrow
   (p_{12}\text{ lost})\lor(p_{13}\text{ lost}).       \tag{5}
   \]

   If \(p_{13}\) is not lost, A hands off a canonical singleton
   \(p_{13}\)-owner \(D\), reduced channel coordinate
   \(r\in[3/20,47/200]\), and one of two residual \(Q\)--\(D\)
   separating-axis choices.  Its certificate has 262 records, 1,126,102
   accepted leaves, 796 prunes, 1,126,636 binary splits, and 2,253,534
   visited nodes, with maximum depth 35 and minimum strict margin
   \(3.04383212435\times10^{-12}\).

2. **Singleton escape certificate B.**  Under that handoff, B proves that
   \(p_{10}\) is lost.  The proof uses the exclusions of \(p_5\) and \(p_9\)
   but does **not** require an \(L1\) square.  Its theorem API deliberately
   omits the \(p_6\) exclusion, wall constraints, separation between \(Q\)
   and the putative \(p_{10}\)-owner, and all other point exclusions.  It
   also proves the reduced orientation guard

   \[
   a_D\in[-6/25,-17/100],                   \tag{6}
   \]

   which is an explicit input to the midpoint certificate below.  The
   committed production certificate covers 111 roots in 54,763 nodes, with
   27,401 accepted leaves, 36 prunes, and 27,326 binary splits.  It reaches
   maximum depth 25 and has minimum strict margin
   \(1.03242693283\times10^{-8}\).  Its file SHA-256 is
   `0bbe4e862b4616bab30b07947ded306ec03d73964c6b726c694ead40b783a40b`.

3. **Special midpoint/co-hit certificate.**  In the canonical escape, the
   midpoint of \(p_{10},p_{14}\) lies strictly inside \(D\).  Hence no unit
   square interior-disjoint from \(D\) can contain both points in its closed
   set.  This deletes the co-hit edge \((p_{10},p_{14})\).  The replay covers
   both residual branches from A, the guarded interval (6), and
   \(r\in[3/20,47/200]\).  Its eight roots replay in 806 nodes, with 399
   accepted leaves, 8 prunes, 399 binary splits, maximum depth 18, and
   minimum strict margin \(4.10211359470\times10^{-6}\).

There is a second midpoint mechanism which is independent of the special
\(T12\) owner.  For every selected defect tube, the midpoint of its defect
segment lies in the interior of the threaded empty square.  This deletes the
closed co-hit edge between the two endpoints.  The \(R1\) deletion
\((p_6,p_{10})\) is essential to the final finite bridge; deleting any other
subset while retaining it may give redundant strengthening, but omitting it
produces failures.

The \(L1+T12\) hypothesis remains important only for the separate certified
deletion of \((p_9,p_{13})\).  It is not an input to B.

### Exact finite bridge

The target ledger is
`scripts/s17_green_t12_escape_conditional_ledger.py`.  It checks

- 25 tube cases;
- 10,339 carrier sets;
- 4 top-channel cases; and
- 468,685 compatible rows.

The rows split as follows.

| Branch | Rows |
| --- | ---: |
| No \(T12\) | 263,483 |
| \(p_{13}\)-lost alternative of A | 102,601 |
| Singleton-\(p_{13}\) escape | 102,601 |
| **Total** | **468,685** |

With all stated clauses installed, the ledger has zero failures and minimum
reserve zero.  In the singleton escape it consumes

- \(p_{12}\) lost from A;
- \(p_{10}\) lost from B;
- the special \((p_{10},p_{14})\) co-hit deletion;
- the generic tube-midpoint deletions, essentially \(R1:(p_6,p_{10})\);
- \(L2+T13\Rightarrow p_{13}\) unused; and
- the existing \(L1+T12\) deletion of \((p_9,p_{13})\).

Thus the combinatorial implication needed for (4) is exact and finite.  The
completed aggregate replay verifies every geometric manifest and reruns the
complete stack before consuming this implication.

## Authoritative artifacts

The compact entry points for the active proof are these.

| Role | Artifact |
| --- | --- |
| Target constants | `scripts/s17_green_deformed_target.py` |
| Boundary classification | `scripts/s17_green_deformed_classification.py` |
| Carrier graph | `scripts/s17_green_deformed_carrier_graph.py` |
| Theorem assembler | `scripts/s17_green_deformed_bound.py` |
| Endpoint disjunction A | `scripts/s17_green_t12_endpoint_disjunction_correlated.py` |
| A certificate | `doc/certificates/s17-green-t12-endpoint-disjunction-correlated.cert.json` |
| Escape certificate B | `scripts/s17_green_t12_p10_loss_correlated.py` |
| B certificate | `doc/certificates/s17-green-t12-p10-loss-correlated.cert.json` |
| Special midpoint/co-hit | `scripts/s17_green_t12_p13_midpoint_cohit_correlated.py` |
| Special midpoint certificate | `doc/certificates/s17-green-t12-p13-midpoint-cohit-correlated.cert.json` |
| Generic defect midpoint audit | `scripts/s17_green_defect_midpoint_cohits.py` |
| Conditional \(L2+T13\) repair | `scripts/s17_green_l2_t13_p13_unused_correlated.py` |
| \(L2+T13\) certificate | `doc/certificates/s17-green-l2-t13-p13-unused-correlated.cert.json` |
| \(L1+T12\) co-hit range proof | `scripts/s17_green_t12_l1_cohit_correlated_range.py` |
| Finite escape ledger | `scripts/s17_green_t12_escape_conditional_ledger.py` |
| Perturbed-scaffold exposition | `doc/s17_perturbed_green_scaffold.tex` |

The intended focused replays are

~~~bash
make verify-s17-green-t12-endpoint-disjunction
make verify-s17-green-t12-p10-loss
make verify-s17-green-t12-p13-midpoint-cohit
make verify-s17-green-defect-midpoint-cohits
make verify-s17-green-t12-escape-ledger
make verify-s17-green-deformed-bound
~~~

The last command is authoritative for promotion.  Passing a local
certificate or the finite ledger alone is not a theorem-level replay.

The endpoint and effective-bound notes remain useful independent references:

- `doc/s17_green_defect_endpoint.tex`;
- `doc/s17_effective_lower_bound.tex`; and
- `doc/s17_perturbed_green_scaffold.tex`.

Files under `continuity-work/` are historical diagnostics from a different
research project.  They are neither the home nor the authoritative state of
the \(s(17)\) argument.

## Promising next steps

### Maintaining the promoted theorem

1. Keep the rendered TeX exposition synchronized with any future manifest
   or certificate change.
2. Preserve the target-specific parameter guards and full aggregate replay
   in future extensions of the stack.
3. If the theorem is to feed the atlas, do so through a separate
   verified source update.  None of this computation belongs in routine
   atlas closure.

### Beyond increment \(19/5000\)

The boundary-classification geometry, considered alone, remains valid only
up to increment

\[
 0.00504806630295\ldots,
\]

where the top chord ceases to dominate the next horizontal gap.  This is not
the operative certificate ceiling, nor a promise that the local certificates
reach it.

The promoted \(\delta=19/5000\) stack uses radius \(47/200\), shared-tree
cut \(183/1000\), owner handoff lower endpoint \(-6/25\), and midpoint
threshold \(37/100\).  The next simple rational probe below the numerically
observed Endpoint-A failure onset is \(\delta=77/20000=0.00385\).  It remains
only a numerical probe, not a theorem target: the fixed radius \(47/200\)
stops covering all channel angles shortly above \(0.00382\), so even
attempting that rung needs
a wider radius and a complete regeneration of every radius-dependent
package.

At increment \(0.004\), the unchanged shared-translation relaxation has
strict feasible models in all four combined A branches; numerical
continuation places their onset near \(0.0038647\).  B and the midpoint
package still pass at \(0.004\), so the obstruction is localized: reaching
that value needs a new correlated geometric inequality in A, not a different
splitter or cut.  The old scalar implications should not be revived; their
failures are genuine.

For a substantially larger improvement, particularly anything approaching
side \(4.6\), the retained fallback is a global stressed-route/capacity
argument.  The new exact local theorem excludes a nine-square selected-row
path with only seven controlled orientations, uniformly through angular
radius \(3/800\).  A separate global route-overlap ellipse proves that a
minimum-side stress has either positive mass on three-contact opposite-wall
routes or substantial shared use by its horizontal and vertical flows.  It
still does not extract the nine-role sign chart.  The theorem, ellipse,
finite route-or-capacity target, and exact remaining gap are documented in
`doc/s17_4p6_stress_route.md`.

## Historical results and dead ends

### Superseded quantitative rungs

The immediately previous promoted endpoint of this deformation programme was
(2), with increment \(7/2000=0.0035\).  The rung before that had increment
\(31/10000=0.0031\), and it already used the present three-branch escape
architecture.  An older promoted endpoint had increment
\(481/250000=0.001924\).  Its final architecture used the
unconditional loss \(T12\Rightarrow p_{13}\), an unconditional extra
\(T13\Rightarrow p_{13}\) repair, and a 366,084-row post-outer ledger with
failure counts

\[
 291\longrightarrow123\longrightarrow85\longrightarrow0.
\]

Those older artifacts remain valid for their own theorem targets, but they
are not the live proof of (1).  The unconditional \(T12\) loss has a sharp
scalar ceiling

\[
 0.001924054<\delta_{T12}<0.001924055,
\]

so it cannot be rescued at \(3/1000\) by deeper subdivision.  The old
post-outer ledger is likewise superseded by the 468,685-row escape ledger.
The unconditional extra \(T13\Rightarrow p_{13}\) loss is replaced by the
stronger conditional statement \(L2+T13\Rightarrow p_{13}\) unused.

An earlier staged next-rung ledger had 366,084 rows and treated the new top
clauses only after the old post-outer split.  It was useful diagnostically,
but the direct three-branch escape ledger is now the authoritative finite
bridge.

### Corrected false hypotheses

| Retired idea | What replaces it |
| --- | --- |
| \(T12\Rightarrow p_{13}\) lost at all larger increments | Endpoint disjunction A plus the singleton escape B and the special midpoint deletion. |
| \(L1\) is essential to make \(p_{10}\) lost in the escape | False.  B uses only the \(p_5,p_9\) exclusions.  \(L1+T12\) is still needed for the distinct \((p_9,p_{13})\) co-hit deletion. |
| Unconditional \(T12\Rightarrow\neg(9,13)\) | False by an exact tangential counterexample.  Use the certified conditional \(L1+T12\) version. |
| The old v2 \(L2+T13\) certificate is uniform through increment \(1/200\) | Not established.  Aggregate validation found an unjustified monotonic reuse of a target-specific parameter package; the original \(\delta=3/1000\) tube domain was not covered merely because the old parameter values were numerically larger.  The current v3 certificate and assembler pin exactly \(\delta=19/5000\), radius \(47/200\). |
| Old single-point \(R0\Rightarrow p_2\) and \(L2\Rightarrow p_{13}\) clauses | Their scalar changes sign near increment \(0.001425518882\).  Use disjunctive outer losses and two-tube repairs. |
| Natural Green scaffold is an unavoidable set | It has six robust empty-square tubes.  Classify and charge the tubes instead of denying them. |
| Fixed scaffold with five new top/right channels | Its corrected finite audit retains deficient rows; the deformed two-channel scaffold is cleaner. |

### Approaches unlikely to improve the local bound

- Orientation-free unavoidable points plateau computationally near side
  \(4.37\); the known 17-point sheared four-column example already certifies
  how weak this relaxation is.
- Generic placement branch-and-bound has stalled near \(4.416\).  More
  subdivision of the same relaxation does not address the orientation
  correlations used here.
- Scalar stress, route length, or obliquity alone admits abstract assignments
  that satisfy the current budgets.  Signed geometry and actual incidence
  are essential.
- Crosscut topology alone does not bound the capacities of the two
  complementary regions; nonconsecutive contacts can create pockets.
- A successful local interval box is not a global proof.  Coverage,
  deterministic replay, and the theorem-level manifest are mandatory.

The older side-\(4.6\) experiments remain useful diagnostics, but they should
not be presented as a nearly completed proof.  `OPEN_QUESTIONS.md` records
their wall/corner lemmas, false chord-surplus proposal, failed counting step,
and numerical packing searches.  Reaching \(4.6\) appears to require the
global stressed-route programme or another genuinely new scaffold.

## Validation and promotion discipline

- Separate theorem, exact audit, interval certificate, numerical probe, and
  conjecture in every status report.
- A computational theorem input requires a committed generator and
  certificate, outward-rounded or exact replay without the optimizer,
  deterministic coverage, and tamper rejection.
- The theorem assembler must check the exact target and statement consumed
  by the ledger; matching filenames are not enough.  Target-specific
  certificates require exact parameter equality unless their manifests
  explicitly certify a uniform range and its domain containment.
- Countermodels should replace false proof text, not be buried beneath it.
- Routine `make atlas` remains pure closure over persisted rows.  Any future
  bound promotion belongs in an explicit source-update step.

At the present stopping point the mathematical architecture for the explicit
increment \(19/5000\) is complete, the finite charge implication is exact,
all twelve certificate inputs are promoted, and the full aggregate theorem
replay passes.  This establishes (1).
