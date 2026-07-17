# Improving the lower bound on \(s(17)\): consolidated research state

Status date: 17 July 2026

## Current target and status

Put

\[
 L_0:=\frac{40\sqrt2+19}{17}=4.445208382054341\ldots,
 \qquad
 \delta:=\frac1{250}.
\]

The promoted theorem is the explicit bound

\[
 \boxed{s(17)>L_0+\delta
 =4.449208382054341291\ldots}.              \tag{1}
\]

This is a genuinely numerical improvement, not merely the assertion that
the published endpoint inequality is strict.  The geometry and finite ledger
are evaluated at the chosen side \(L_0+1/250\); compact attainment is used
only in the final step, to turn exclusion at that side into the strict sign
in (1).

**Theorem status.**  The full aggregate replay passes.  It pins thirteen
certificate manifests to the exact target, checks 18 classification faces
and 6 defects, 25 tube cases, 25 carrier types and 10,339 carrier sets, and 4
top-channel cases.  Its 571,286 finite rows split as
\(263{,}483+102{,}601+102{,}601+102{,}601\); there are zero failures and
minimum reserve zero, and the minimum Farkas margin is
\(1.91477472760\times10^{-10}\).  The ledger
forces \(U+R\ge E\), contradicting (3), and attainment makes the displayed
bound strict.  Thus (1) is now a promoted repository theorem.  It supersedes
the previous concrete bound

\[
 s(17)>L_0+\frac{19}{5000}
      =4.449008382054341291\ldots .          \tag{2}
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

At \(\delta=1/250\), exact boundary analysis preserves

- the eighteen-face triangulation;
- all seventeen unit mesh edges;
- the same six defect edges and twenty-five conservative tube cases; and
- the 10,339-set conservative carrier forest enumeration.

Every empty packed square is therefore an old defect tube, an old carrier,
or one of the two closed top channels \(T12,T13\).  The exact monotone angular
cost proves that every feasible channel has reduced-orientation radius less
than the safe rational cutoff \(241/1000\); the global packages and endpoint
residual certificate use this same shared radius.  The former cutoff
\(6/25\) is genuinely too small at this target: the positive feasible tail
reaches \(0.2404995920\ldots\).

The key replacement for the earlier coarse quadratic angle bound is exact.
Writing \(x=r^2\), the channel's angular cost is

\[
 A(x)=\sqrt{2-x}+\frac{x}{2}-\sqrt2,
 \qquad
 A'(x)=\frac{\sqrt{2-x}-1}{2\sqrt{2-x}}>0
 \quad(0\le x<1).
\]

At the promoted endpoint,
\(0.2404995920\ldots<241/1000\), and the outward-rounded audit gives
\(\eta-A((241/1000)^2)<-3.40\times10^{-5}\).  Thus the radius cover is an
exact monotonicity argument rather than the orientation-free relaxation which
failed numerically at this rung.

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

## Live certificate architecture at \(\delta=1/250\)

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
\(\delta=1/250\) and channel radius \(241/1000\).  It closes 512 SAT
branches in 95,178 nodes: 46,930 accepted leaves, 915 pruned leaves, 47,333
binary splits, and maximum depth 23.  Its minimum strict margin is
\(4.21570549043\times10^{-6}\), and its file SHA-256 is
`6229f921c783af7bcb8d36e443d57962ad31cd5f2428356445faa213b091ca74`.

### The nested \(T12\) residual and its repairs

The old unconditional implication \(T12\Rightarrow p_{13}\) lost is false at
this scale.  More subtly, the \(\delta=19/5000\) implication that at least one
of \(p_{12},p_{13}\) is lost no longer follows at \(\delta=1/250\).  The live
proof therefore exposes, rather than suppresses, the double-singleton
residual.

1. **Nested endpoint residual.**  Exact interval--Farkas replay first proves
   that either \(p_{13}\) is lost or it has one of two canonical singleton
   owners.  In the latter case

   \[
   r\in[3/20,241/1000]
   \]

   and the residual \(Q\)--owner separating axis is either
   \((\mathrm{owner}_f,-1)\) or \((q_e,+1)\).  Conditional on this handoff,
   the same certificate proves either that \(p_{12}\) is lost or that a
   canonical singleton \(p_{12}\)-owner survives in the smaller box

   \[
   r\in[3/20,183/1000],\qquad
   a_{12}\in[-19/100,-3/25],                 \tag{5}
   \]

   with \(p_8\) escaping through its \(f^-\) face and residual separating
   choice \((\mathrm{owner}_e,-1)\) or \((q_f,-1)\).  This is a genuine
   three-way theorem: \(p_{13}\) lost; \(p_{13}\) singleton but \(p_{12}\)
   lost; or both canonical singleton owners survive.

   The certificate has 254 one-owner records and deliberately has no coupled
   two-owner records.  It replays 189,011 accepted leaves, 399 prunes, 189,156
   binary splits and 378,566 visited nodes, with maximum depth 34 and minimum
   strict margin \(1.91477472760\times10^{-10}\).  Its file SHA-256 is
   `8c853c5e7c321e8d40c3194f269e86c460bd9071e3d6b29ff4bdc16e653cdcd4`.

2. **Candidate B and its widened guard.**  Whenever the canonical
   \(p_{13}\)-owner survives, B proves that \(p_{10}\) is lost.  It uses the
   exclusions of \(p_5\) and \(p_9\), but not an \(L1\) square; its theorem
   API also omits the \(p_6\) exclusion, wall constraints, \(Q\)--putative
   \(p_{10}\)-owner separation, and every other point exclusion.  The full
   handed-off orientation guard is now

   \[
   a_D\in[-241/1000,-17/100],                \tag{6}
   \]

   widened from the old lower endpoint \(-6/25\) to cover the new channel
   tail.  Its canonical working window is
   \([-241/1000,-867/5000]\); the remaining upper sliver is discharged by
   the certificate's explicit refinement.  The production replay covers 111
   roots in 54,437 nodes, with 27,242 accepted leaves, 32 prunes, 27,163
   binary splits, maximum depth 26, and minimum strict margin
   \(1.38848568199\times10^{-8}\).  Its file SHA-256 is
   `aa83de9f69b98e67e52fc4c50064f48df5bc688100b3862155490369ccd11cf2`.

3. **Special midpoint/co-hit certificate.**  In the canonical
   \(p_{13}\)-escape, the midpoint of \(p_{10},p_{14}\) lies strictly inside
   its owner \(D\).  Hence no unit square interior-disjoint from \(D\) can
   contain both points in its closed set, deleting the co-hit edge
   \((p_{10},p_{14})\).  The replay covers both residual branches, (6), and
   \(r\in[3/20,241/1000]\).  Its eight roots replay in 848 nodes, with 420
   accepted leaves, 8 prunes, 420 binary splits, maximum depth 17, and
   minimum strict margin \(1.86884261447\times10^{-6}\).  Its file SHA-256 is
   `febff32455de6e15e47d992d8ec94c84fe11fe355f0b20ad1bd96c242d9e261f`.

4. **Conditional \(L1+p_8\)-loss lemma.**  This is the new geometric input
   which makes the double-singleton branch usable.  In the box (5), suppose
   an \(L1=(p_5,p_9)\)-threaded square \(F\) is selected.  The certificate
   uses its local notation \(D\) for the canonical \(p_{12}\)-owner and
   proves that \(p_8\) has no singleton owner \(S\) which excludes \(p_4\)
   and is interior-disjoint from \(D\) and \(F\).  Therefore \(p_8\) is lost.
   It intentionally drops
   \(Q\)--\(S\), \(D\)--\(F\), and \(Q\)--\(F\) disjointness, all further
   containment conditions on \(Q,F\), and every \(S\)-point exclusion except
   \(p_4\).

   Its 512 roots are the product of 2 residual \(Q\)--\(D\) choices, 8
   \(D\)--\(S\) choices, 8 \(F\)--\(S\) choices, and 4 escape faces for
   \(p_4\).  Exact support elimination handles the channel triangle and the
   \(L1\) translation rectangle.  Replay gives 10,413 accepted leaves, no
   prunes, 9,901 binary splits and 20,314 visited nodes, with maximum depth
   12 and minimum strict margin \(8.93118764056\times10^{-7}\).  Its file
   SHA-256 is
   `a83fc9b154ea28d1c9aa7f8c60d089837835614902028de4f55a7ffa2c4057d9`.

The \(p_8\)-loss lemma is conditional, not a global extra loss: the finite
ledger consumes it only when both the double-singleton residual and \(L1\)
occur.  The older \(L1+T12\) package still independently deletes
\((p_9,p_{13})\), and it is not an input to B.

There is also a midpoint mechanism independent of the special \(T12\) owner.
For every selected defect tube, the midpoint of its defect segment lies in
the interior of the threaded empty square.  This deletes the closed co-hit
edge between the two endpoints.  The \(R1\) deletion \((p_6,p_{10})\) is
essential to the final finite bridge; omitting it produces failures.

### Exact finite bridge

The target ledger is
`scripts/s17_green_t12_escape_conditional_ledger.py`.  It checks

- 25 tube cases;
- 10,339 carrier sets;
- 4 top-channel cases; and
- 571,286 compatible rows.

The rows split as follows.

| Branch | Rows |
| --- | ---: |
| No \(T12\) | 263,483 |
| \(p_{13}\)-lost alternative | 102,601 |
| Singleton \(p_{13}\), with \(p_{12}\) lost | 102,601 |
| Double-singleton residual | 102,601 |
| **Total** | **571,286** |

With all stated clauses installed, the ledger has zero failures and minimum
reserve zero.  The three \(T12\) alternatives respectively contribute the
following forced losses:

- \(p_{13}\) in the first branch;
- \(p_{12},p_{10}\) in the ordinary singleton escape; and
- \(p_{10}\) in the double-singleton escape, with the conditional extra loss
  of \(p_8\) whenever \(L1\) is selected.

In that last \(L1\) case the upper-middle disjunction makes the actual masks
either \(\{p_8,p_9,p_{10}\}\) or \(\{p_8,p_{10},p_{12}\}\).  The ledger also
consumes the special \((p_{10},p_{14})\) co-hit deletion in both singleton
escapes, the generic defect-midpoint deletions (essentially
\(R1:(p_6,p_{10})\)), \(L2+T13\Rightarrow p_{13}\) unused, and the existing
\(L1+T12\) deletion of \((p_9,p_{13})\).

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
| Nested endpoint residual | `scripts/s17_green_t12_endpoint_disjunction_correlated.py` |
| Endpoint residual certificate | `doc/certificates/s17-green-t12-endpoint-disjunction-correlated.cert.json` |
| Escape certificate B | `scripts/s17_green_t12_p10_loss_correlated.py` |
| B certificate | `doc/certificates/s17-green-t12-p10-loss-correlated.cert.json` |
| Special midpoint/co-hit | `scripts/s17_green_t12_p13_midpoint_cohit_correlated.py` |
| Special midpoint certificate | `doc/certificates/s17-green-t12-p13-midpoint-cohit-correlated.cert.json` |
| Conditional \(L1+p_8\) loss | `scripts/s17_green_t12_l1_p8_loss_correlated.py` |
| \(L1+p_8\) certificate | `doc/certificates/s17-green-t12-l1-p8-loss-correlated.cert.json` |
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
make verify-s17-green-t12-l1-p8-loss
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

### Beyond increment \(1/250\): working programme

The boundary-classification geometry, considered alone, remains valid only
up to increment

\[
 0.00504806630295\ldots,
\]

where the top chord ceases to dominate the next horizontal gap.  This is not
the operative certificate ceiling, nor a promise that the local certificates
reach it.

The promoted stack uses radius \(241/1000\), middle cut \(183/1000\), the
candidate-B guard \([-241/1000,-17/100]\), and midpoint threshold \(37/100\).
No larger increment has yet been certified.  The right next experiment is a
parameter sweep of every target-specific package, including the new
double-singleton and conditional \(p_8\) certificates, to locate the first
*genuine* feasible countermodel rather than guessing which old package is the
bottleneck.  Once a rational next target is chosen, every radius-dependent
package and the full theorem assembler must be regenerated and replayed.

The important structural gain is that the former Endpoint-A ceiling near
\(0.0038647\) is no longer an operative ceiling: the proof now hands its
feasible double-singleton models to a separate geometric lemma.  A promising
local extension should preserve that nested interface and ask what extra
conditional loss is available in any newly exposed residual, instead of
trying to force the old two-point disjunction back into existence.  This is a
working strategy, not a claim that the present stack reaches the
classification ceiling above.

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
(2), with increment \(19/5000=0.0038\).  Its Endpoint-A theorem forced one of
\(p_{12},p_{13}\) to be lost and its three-way ledger had 468,685 rows.  The
preceding rungs had increments \(7/2000=0.0035\) and
\(31/10000=0.0031\); the latter already used the ordinary singleton-escape
repair.  An older promoted endpoint had increment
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
post-outer and 468,685-row ledgers are superseded by the 571,286-row
double-singleton ledger.
The unconditional extra \(T13\Rightarrow p_{13}\) loss is replaced by the
stronger conditional statement \(L2+T13\Rightarrow p_{13}\) unused.

An earlier staged next-rung ledger had 366,084 rows and treated the new top
clauses only after the old post-outer split.  It was useful diagnostically,
but the direct four-branch escape ledger is now the authoritative finite
bridge (one no-\(T12\) branch and three \(T12\) alternatives).

### Certified dead end: the old four coupled Endpoint-A LPs

At \(\delta=19/5000\), four coupled six-variable LP families closed the
middle product of two \(p_{12}\)-owner branches and two \(p_{13}\)-owner
branches while retaining the common channel translations.  All four
relaxations are genuinely feasible at \(\delta=1/250\).  This is not an
interval-subdivision failure: a feasible model remains feasible inside some
subbox, so deeper splitting cannot manufacture a Farkas contradiction.

The live endpoint certificate therefore contains 254 one-owner records and
zero combined records.  The old `Box6`/`combined_rows` implementation and its
exact row-sign audit remain in
`scripts/s17_green_t12_endpoint_disjunction_correlated.py` only as a
reproducible diagnostic; they are intentionally absent from generation,
replay, and the theorem statement.  The replacement is the nested residual
handoff plus the conditional \(L1+p_8\)-loss theorem.  The older
\(\delta=19/5000\) certificate remains valid at its own target.

### Corrected false hypotheses

| Retired idea | What replaces it |
| --- | --- |
| \(T12\Rightarrow p_{13}\) lost at all larger increments | The nested endpoint residual, candidate B, midpoint deletion, and conditional double-singleton \(p_8\) loss. |
| \(L1\) is essential to make \(p_{10}\) lost in the escape | False.  B uses only the \(p_5,p_9\) exclusions.  \(L1+T12\) is still needed for the distinct \((p_9,p_{13})\) co-hit deletion. |
| Unconditional \(T12\Rightarrow\neg(9,13)\) | False by an exact tangential counterexample.  Use the certified conditional \(L1+T12\) version. |
| The old v2 \(L2+T13\) certificate is uniform through increment \(1/200\) | Not established.  Aggregate validation found an unjustified monotonic reuse of a target-specific parameter package; the original \(\delta=3/1000\) tube domain was not covered merely because the old parameter values were numerically larger.  The current v3 certificate and assembler pin exactly \(\delta=1/250\), radius \(241/1000\). |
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
increment \(1/250\) is complete, the finite charge implication is exact,
all thirteen certificate inputs are promoted, and the full aggregate theorem
replay passes.  This establishes (1).
