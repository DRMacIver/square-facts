# Improving the lower bound on \(s(17)\): consolidated research state

Status date: 17 July 2026

## Current target and status

Put

\[
 L_0:=\frac{40\sqrt2+19}{17}=4.445208382054341\ldots,
 \qquad
 \delta:=\frac1{200}.
\]

The promoted theorem is the explicit bound

\[
 \boxed{s(17)>L_0+\delta
 =4.450208382054341291\ldots}.              \tag{1}
\]

This is a genuinely numerical improvement, not merely the assertion that
the published endpoint inequality is strict.  The geometry and finite ledger
are evaluated at the chosen side \(L_0+1/200\); compact attainment is used
only in the final step, to turn exclusion at that side into the strict sign
in (1).

**Theorem status.**  The full aggregate replay passes and pins fourteen
committed certificate manifests and the exact theorem wiring to this target.
It checks 18 classification faces and 6 defects, 25 tube cases, 25 carrier
types and 10,339 carrier sets, and 4 top-channel cases.  The 634,562 finite
rows split as
\(263{,}483+3\mathbin{\cdot}102{,}601+63{,}276\); there are zero failures and
minimum reserve zero.  The weakest local Farkas margin is
\(1.99418732628\times10^{-9}\).  The direct channel--tube overlap lower bound
is greater than \(0.0200011262671\), and the largest adjacent-tube axis gap is less than
\(-0.0159965429520\).  The retained outer package has minimum uniform,
\(L0\), and doubleton margins \(0.00180117752187\),
\(0.000393910788804\), and \(0.00533486413337\), respectively.  The ledger
forces \(U+R\ge E\), contradicting (3), and attainment makes the displayed
bound strict.  Thus (1) is a promoted repository theorem.  It supersedes

\[
 s(17)>L_0+\frac9{2000}
      =4.449708382054341291\ldots .          \tag{2}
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

At \(\delta=1/200\), exact boundary analysis preserves

- the eighteen-face triangulation;
- all seventeen unit mesh edges;
- the same six defect edges and twenty-five conservative tube cases; and
- the 10,339-set conservative carrier forest enumeration.

Every empty packed square is therefore an old defect tube, an old carrier,
or one of the two closed top channels \(T12,T13\).  The exact monotone angular
cost proves that every feasible channel has reduced-orientation radius less
than the safe rational cutoff \(27/100\); the global packages and endpoint
residual certificate use this same shared radius.  The exact feasible
endpoint is \(0.269560243218556\ldots\), so the narrow positive tail below
the rational cutoff must be retained rather than rounded away.

The key replacement for the earlier coarse quadratic angle bound is exact.
Writing \(x=r^2\), the channel's angular cost is

\[
 A(x)=\sqrt{2-x}+\frac{x}{2}-\sqrt2,
 \qquad
 A'(x)=\frac{\sqrt{2-x}-1}{2\sqrt{2-x}}>0
 \quad(0\le x<1).
\]

At the target endpoint,
\(0.269560243218556\ldots<27/100\), and exact evaluation gives
\(A((27/100)^2)-\eta=3.31787970482\ldots\times10^{-5}\).  Thus the radius cover is an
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
earlier increments \(1/250\), \(19/5000\), and \(481/250000\) remain valid but
are no longer the immediate predecessor.

## Live certificate architecture at \(\delta=1/200\)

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
\(\delta=1/200\) and channel radius \(27/100\).  It closes 512 SAT branches
in 98,394 nodes: 48,538 accepted leaves, 915 pruned leaves, 48,941 binary
splits, and maximum depth 24.  Its minimum strict margin is
\(7.74068054793\times10^{-6}\), and its file SHA-256 is
`1dc7a1adf834684368a788e6f63cff72d4a9ad507318e7c7dd281541e99affc9`.

The upper-middle range certificate now covers \([0,1/200]\) with 28 exact
endpoint slabs.  It replays 42 strict projection charts on each slab, 1,176
in total, together with 38 structural charts and 336 weak charts.  Its
minimum strict margin is \(0.0202065299533\).  Normal replay authenticates the
committed 26-slab \(9/2000\) prefix, regenerates the two appended slabs, and
reruns every range-wide audit; a slower full 28-slab regeneration remains
available.  The promoted certificate SHA-256 is
`a1f850427ace6a6ca1b2afdd10643003a969865028bff45da8206ef31c83e330`.

### The nested \(T12\) residual and its repairs

The old unconditional implication \(T12\Rightarrow p_{13}\) lost is false at
this scale.  More subtly, the \(\delta=19/5000\) implication that at least one
of \(p_{12},p_{13}\) is lost no longer follows at \(\delta=1/200\).  The live
proof therefore exposes, rather than suppresses, the double-singleton
residual.

1. **Nested endpoint residual.**  Exact interval--Farkas replay first proves
   that either \(p_{13}\) is lost or it has one of two canonical singleton
   owners.  In the latter case

   \[
   r\in[57/400,27/100]
   \]

   and the residual \(Q\)--owner separating axis is either
   \((\mathrm{owner}_f,-1)\) or \((q_e,+1)\).  Conditional on this handoff,
   the same certificate proves either that \(p_{12}\) is lost or that a
   canonical singleton \(p_{12}\)-owner survives in the smaller box

   \[
   r\in[57/400,41/200],\qquad
   a_{12}\in[-41/200,-17/200],               \tag{5}
   \]

   with \(p_8\) escaping through its \(f^-\) face and residual separating
   choice \((\mathrm{owner}_e,-1)\) or \((q_f,-1)\).  This is a genuine
   three-way theorem: \(p_{13}\) lost; \(p_{13}\) singleton but \(p_{12}\)
   lost; or both canonical singleton owners survive.

   The certificate has 254 one-owner records and deliberately has no coupled
   two-owner records.  It replays 148,878 accepted leaves, 788 prunes, 149,412
   binary splits and 299,078 visited nodes, with maximum depth 30 and minimum
   strict margin \(1.99418732628\times10^{-9}\).  Its file SHA-256 is
   `05bbf48c493ba22cb3724716dab974ea8c5db2c841d086fba718cd73578774f7`.

2. **Candidate B, split at radius \(21/100\).**  Whenever the canonical
   \(p_{13}\)-owner survives, B confines its reduced orientation to

   \[
   a_D\in[-27/100,-17/100].                  \tag{6}
   \]

   The canonical working window is \([-27/100,-867/5000]\); the remaining
   upper sliver is discharged by an explicit refinement.  On the low-radius
   slab \(r\in[57/400,21/100]\), B proves that \(p_{10}\) is lost.  On the
   high-radius slab \(r\in[21/100,27/100]\), it instead hands off a canonical
   singleton owner of \(p_{10}\).  The theorem uses the exclusions of
   \(p_5,p_9,p_6\), but not an \(L1\) square; it omits wall constraints,
   \(Q\)--putative-owner separation, and all other point exclusions.

   The production replay covers 114 roots in 854,336 nodes, with 230,605
   accepted leaves, 196,620 prunes, 427,111 binary splits, maximum depth 32,
   and minimum strict margin \(8.64956128943\times10^{-9}\).  Its file SHA-256
   is
   `ad72af169d817de2ae34a45b0da457ad80074172b9a3d75f5a6a9f27db2cf0d5`.

3. **High-radius \(L1\)-exclusion tail.**  Suppose the high-radius handoff
   retains a singleton \(p_{10}\)-owner \(S\).  A separate exhaustive theorem
   proves that no \(L1\)-threaded empty square can be interior-disjoint from
   \(S\).  Its exact domain is

   \[
   r\in[21/100,27/100],\qquad
   a_D\in[-27/100,-867/5000].
   \]

   The discrete cover begins with
   \(2\times8\times4\times4\times8=2{,}048\) cells for the \(Q\)--\(D\),
   \(D\)--\(S\), \(p_5\)-escape, \(p_9\)-escape, and \(L1\)--\(S\)
   choices.  Twenty-one cells are refined by the four \(p_6\)-escape faces,
   giving 2,027 generic and 84 refined roots, 2,111 in total.  Deterministic
   replay visits 4,519,791 nodes: 2,260,951 leaves and 2,258,840 splits, with
   no prunes, maximum depth 24, and minimum strict margin
   \(2.26107571347\times10^{-8}\).  The deterministic-gzip certificate has
   SHA-256
   `4a02034353d3a83408c65f97532b29cf35d2c4067f68f4b5f7fa2629f2c1c48f`.

4. **Special midpoint/co-hit certificate.**  In the canonical
   \(p_{13}\)-escape, the midpoint of \(p_{10},p_{14}\) lies strictly inside
   its owner \(D\).  Hence no unit square interior-disjoint from \(D\) can
   contain both points in its closed set, deleting the co-hit edge
   \((p_{10},p_{14})\).  The replay covers both residual branches, (6), and
   \(r\in[57/400,27/100]\).  Its eight roots replay in 2,474 nodes, with 1,231
   accepted leaves, 10 prunes, 1,233 binary splits, maximum depth 22, and
   minimum strict margin \(1.12739721085\times10^{-6}\).  Its file SHA-256 is
   `27ea36114914c582180383cfbd359a886f97c8814514964c76f763b51eb22bff`.

5. **Conditional \(L1+p_8\)-loss lemma.**  This is the geometric input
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
   \(L1\) translation rectangle.  Replay gives 10,893 accepted leaves, no
   prunes, 10,381 binary splits and 21,274 visited nodes, with maximum depth
   12 and minimum strict margin \(2.52578073345\times10^{-7}\).  Its file
   SHA-256 is
   `5baa8feb7fdf389323a13dbda378c708b83581ab9cab81869ae8ab176532f03c`.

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
- 634,562 compatible rows.

The rows split as follows.

| Branch | Rows |
| --- | ---: |
| No \(T12\) | 263,483 |
| \(p_{13}\)-lost alternative | 102,601 |
| Low-radius singleton \(p_{13}\), with \(p_{12},p_{10}\) lost | 102,601 |
| \(p_{12},p_{13}\) double-singleton residual | 102,601 |
| High-radius \(p_{13},p_{10}\) singleton tail, with \(p_{12}\) lost and \(L1\) excluded | 63,276 |
| **Total** | **634,562** |

With all stated clauses installed, the ledger has zero failures and minimum
reserve zero.  The four \(T12\) alternatives respectively contribute the
following forced losses:

- \(p_{13}\) in the first branch;
- \(p_{12},p_{10}\) in the low-radius singleton escape;
- \(p_{10}\) in the double-singleton escape, with the conditional extra loss
  of \(p_8\) whenever \(L1\) is selected; and
- \(p_{12}\) in the high-radius \(p_{13},p_{10}\) singleton tail, where the
  tail theorem excludes \(L1\).

In the double-singleton \(L1\) case the upper-middle disjunction makes the
actual masks
either \(\{p_8,p_9,p_{10}\}\) or \(\{p_8,p_{10},p_{12}\}\).  The ledger also
consumes the special \((p_{10},p_{14})\) co-hit deletion whenever the
\(p_{13}\)-owner survives, the generic defect-midpoint deletions (essentially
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
| High-radius \(L1\)-exclusion tail | `scripts/s17_green_t12_p10_l1_tail_correlated.py` |
| Tail certificate | `doc/certificates/s17-green-t12-p10-l1-tail-correlated.cert.json.gz` |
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
make verify-s17-green-t12-p10-l1-tail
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

### Beyond increment \(1/200\): working programme

The next clean rational targets are

\[
 \delta=\frac{21}{4000}=0.00525,
 \qquad
 \delta=\frac{23}{4000}=0.00575.
\]

They would give, respectively,

\[
 s(17)>L_0+\frac{21}{4000}
       =4.450458382054341291\ldots,
 \qquad
 s(17)>L_0+\frac{23}{4000}
       =4.450958382054341291\ldots .
\]

A numerical threshold scan at \(21/4000\) puts the grouped \(p_{12}\)
double-singleton endpoint at about \(0.208178848\), still strictly below the
current Candidate-B split \(21/100\).  This is promising evidence that the
existing four-way \(T12\) ledger needs no new branch at the next rung, but it
is not a certificate and is not an input to (1).

The old \(T13\Rightarrow p_{14}\) theorem already has a scratch certificate
at \(23/4000\): 128 branches, 60,744 accepted leaves, 189 prunes, maximum
depth 27, and minimum margin \(1.56915511845\times10^{-8}\).  It is not yet a
promoted repository input.  The large \(T12\) Candidate-B and high-radius
tail certificates, together with every other target-specific package, must
also be regenerated and replayed at each new target, so this local \(T13\)
result is not by itself a bound.

The old apparent boundary-classification ceiling
\(0.00504806630295\ldots\) came from separating the top chord from the side
wall.  Retaining their exact correlation removes that obstruction.  The
classification has exact audits at increments \(.006,.008,.010\), and its
present side-wall form survives until

\[
 \delta_{\rm wall}=0.04081553954145838\ldots .
\]

This is only classification evidence, not a theorem that the loss packages
or finite bridge survive that far.  The first genuine failure found in the
current local stack is instead

\[
 T13\Rightarrow p_{14}\text{ lost},
 \qquad
 \delta_{T13}=0.00587230493214\ldots .
\]

An explicit \(\delta=.006\) channel/owner configuration proves that this is
real geometry rather than interval dependency.  The proposed replacement
\(p_{15}\) lost is also false.  More extensive exact countermodels rule out
using unconditional loss of \(p_{10}\) or \(p_{12}\), unconditional exclusion
of \(R1\), or unconditional deletion of \((p_6,p_{11})\) in that surviving
owner branch.

#### Candidate \(T13\) replacement stack at \(\delta=.006\)

The following results are not inputs to theorem (1).  The conditional
\(R1\) deletion is a committed certificate; the other geometric audits and
the replacement ledger are promising scratch evidence which still require
promotion and integration.

- An exact outward-Farkas projection of the surviving \(T13\) channel and
  \(p_{14}\)-owner passes.  It visits 197,435 nodes, with 15,718 Farkas leaves,
  81,928 channel prunes, 1,072 retained boxes, 98,717 splits, maximum depth
  29, and minimum margin \(1.95595785124\times10^{-8}\).  Every retained box
  lies in
  \[
   r\in[-0.2599731445,-0.1800292969],\qquad
   \det(q_f,d_e)\in[-0.0019975026,0.0019999616].
  \]
- The exact-dot audit for the candidate \((p_{10},p_{11})\) co-hit deletion
  now passes all 96 roots.  It visits 393,944 nodes, with 197,020 leaves and
  196,924 splits, maximum depth 19, and minimum margin
  \(1.03706195110\times10^{-7}\).  This is still a scratch result rather than
  a promoted theorem input.
- The conditional \(R1\) deletion of \((p_6,p_{11})\) has a complete committed
  certificate with the corrected exhaustive cover: 12 roots, namely 3
  correlated \(p_5\)-escape cases times 4 separating axes.  Replay visits
  5,906 nodes, with 2,959 leaves and 2,947 splits, maximum depth 13, and
  minimum margin \(5.17736796459\times10^{-6}\).  The certificate SHA-256 is
  `7a0446d7d7dd8f83a2ab6336ed4b9a0c1cec851fe70056bbd32c51438ddb5ff5`.
  The earlier eight-root count was incomplete and is discarded.
- The \(p_{11}\)-loss audit has certified 96 of its 160 coarse roots: 0--7,
  40--87, and 120--159.  Those completed roots account for 746,288 certified
  nodes and have minimum margin \(2.6312\times10^{-8}\).  The unresolved
  coarse roots 8--39 and 88--119 are to be split by the exact \(p_{10}\)
  escape face \(e^-\) or \(f^+\), producing 128 refined roots.  No proof of
  those refined roots has yet been retained.
- An exact finite ledger closes 603,518 rows, with zero failures and minimum
  reserve zero, if supplied with the intrinsic \((p_{13},p_{14})\) deletion,
  \(p_{11}\) lost, deletion of \((p_{10},p_{11})\), and the conditional
  \(R1\) deletion just described.  The previously proposed deletion
  \((p_{10},p_{15})\) is unnecessary.

The decisive mathematical input is therefore completion of the \(p_{11}\)
loss proof in the projected surviving branch.  The projection and
\((p_{10},p_{11})\) co-hit results must also be promoted from scratch audits
to committed reproducible certificates and wired, with the existing \(R1\)
certificate, to the 603,518-row ledger before a target above the old \(T13\)
ceiling can be promoted.

At the larger phase threshold

\[
 \delta_{\rm defect}
 =\frac{47-12\sqrt2-17\sqrt3}{34}
 =0.01719333890741016\ldots,
\]

the six old defect edges become unit and then short, so proper old-defect
tubes disappear.  The interval from \(\delta_{\rm defect}\) to
\(\delta_{\rm wall}\) should be treated as a separate no-tube phase, not as a
smooth continuation of the present proof.  Its simpler ledger still needs a
valid replacement for the same \(T13\) ownership branch.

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
(2), with increment \(9/2000=0.0045\).  It already used the present
634,562-row, four-alternative ledger architecture, but with the smaller
channel radius \(32/125\) and target-specific certificate trees.  The
preceding increment \(1/250=0.004\) used a 571,286-row ledger with one
no-\(T12\) branch and three \(T12\) alternatives.  The increment
\(19/5000=0.0038\) still had an Endpoint-A theorem
forcing one of \(p_{12},p_{13}\) to be lost and a 468,685-row ledger.  Earlier
rungs had increments \(7/2000=0.0035\) and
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
post-outer, 468,685-row, and 571,286-row ledgers are superseded by the
634,562-row four-alternative ledger.
The unconditional extra \(T13\Rightarrow p_{13}\) loss is replaced by the
stronger conditional statement \(L2+T13\Rightarrow p_{13}\) unused.

An earlier staged next-rung ledger had 366,084 rows and treated the new top
clauses only after the old post-outer split.  It was useful diagnostically,
but the direct five-branch escape ledger is now the authoritative finite
bridge (one no-\(T12\) branch and four \(T12\) alternatives).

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
| \(T12\Rightarrow p_{13}\) lost at all larger increments | The nested endpoint residual, low-radius Candidate B, high-radius \(L1\)-exclusion tail, midpoint deletion, and conditional double-singleton \(p_8\) loss. |
| \(L1\) is essential to make \(p_{10}\) lost throughout the escape | False.  On the low-radius slab B uses the \(p_5,p_9,p_6\) exclusions and no \(L1\) square.  On the high-radius slab \(p_{10}\) need not be lost; the separate tail theorem instead excludes \(L1\). |
| Unconditional \(T12\Rightarrow\neg(9,13)\) | False by an exact tangential counterexample.  Use the certified conditional \(L1+T12\) version. |
| The old v2 \(L2+T13\) certificate is uniform through increment \(1/200\) | False as a certification claim.  Aggregate validation found an unjustified monotonic reuse of a target-specific parameter package; the original \(\delta=3/1000\) tube domain was not covered merely because the old parameter values were numerically larger.  The current v3 certificate and assembler instead pin exactly \(\delta=1/200\), radius \(27/100\). |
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
increment \(1/200\) is complete, the finite charge implication is exact, and
all fourteen certificate inputs are committed and aligned.  The full
aggregate theorem replay passes and establishes (1).
