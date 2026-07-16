# Improving the lower bound on \(s(17)\): research state

Status date: 16 July 2026

## Outcome and recommended next work

A useful-scale concrete improvement is now proved:

\[
 L_0:=\frac{40\sqrt2+19}{17}=4.445208382054341\ldots,
\qquad
 \delta_*:=\frac{481}{250000}=0.001924,
 \qquad
 \boxed{s(17)>L_0+\delta_*
 =4.447132382054341\ldots}.
\]

[Friedman's 2009 survey](https://doi.org/10.37236/28) records the non-strict
bound \(s(17)\ge L_0\) and attributes it to T. Green (2000, private
communication).  The new theorem excludes a packing at the explicit larger
side \(L_0+\delta_*\), rather than merely excluding equality at \(L_0\).

The certified quantitative ladder is now:

| Increment above \(L_0\) | Excluded side | Role |
| ---: | ---: | --- |
| \(10^{-10}\) | \(L_0+10^{-10}\) | first ordinary-decimal deformation theorem |
| \(1/2{,}500{,}000=4\times10^{-7}\) | \(L_0+4\times10^{-7}\) | first promoted certificate rung |
| \(1/2{,}000{,}000=5\times10^{-7}\) | \(L_0+5\times10^{-7}\) | first rung after replacing the coarse channel--tube comparison |
| \(1/625{,}000=1.6\times10^{-6}\) | \(L_0+1.6\times10^{-6}\) | last rung using the independent T12 channel box |
| \(9/1{,}000{,}000=9\times10^{-6}\) | \(L_0+9\times10^{-6}\) | first rung using exact channel correlation in both top losses |
| \(1/100{,}000=10^{-5}\) | \(L_0+10^{-5}\) | last rung using the independent conditional co-hit box |
| \(1/10{,}000=10^{-4}\) | \(4.445308382054341\ldots\) | exact conditional co-hit and correlated upper-middle tangent |
| \(1/1000\) | \(4.446208382054341\ldots\) | first milliscale theorem |
| \(\delta_{\rm old}:=712759441/500000000000\) | \(4.446633900936341291\ldots\) | last certified rung of the old single-point outer package |
| \(3/2000\) | \(4.446708382054341\ldots\) | first rung beyond the old outer scalar ceiling |
| \(481/250000\) | \(4.447132382054341\ldots\) | current theorem; enlarged channel domain and near-maximal endpoint-loss certificates |

Each row was separately assembled and replayed before promotion.  In
particular, the last three rows are not extrapolations from margins at
\(1/1000\).

The successful idea is a quantitative, orientation-sensitive
*defect-charge* argument.  The sixteen-point Green scaffold is deformed along
its unit-circle constraint so that it fills the enlarged container
horizontally.  The bottom and side fences remain tight and only the top fence
acquires slack.  This creates two top channels \(T12,T13\), rather than the
five top-and-right channels produced by keeping the endpoint scaffold fixed.
For a hypothetical seventeen-packing, let \(E\) be the number of squares
whose interiors miss all sixteen points, \(U\) the number of unused points,
and \(R\) the excess incidence in multi-point squares.  Incidence counting
gives
\[
 E=U+R+1,
\]
whereas the certified matching ledger forces \(U+R\ge E\).

The proof is complete in the following layers:

1. the exact deformation and augmented boundary theorem classify every empty
   square, including boundary-contact equality cases, as an old defect tube,
   an old carrier, or a closed \(T12/T13\) channel.  Uniform rhombus and
   tangent audits preserve the 25 tube cases and the conservative 10,339-set
   carrier forest enumeration;
2. correlation-preserving interval--Farkas certificates prove the inherited
   top losses \(T13\Rightarrow p_{14}\) and
   \(T12\Rightarrow p_{13}\).  Exact support elimination proves the
   conditional \(L1+T12\) closed \((p_9,p_{13})\) co-hit exclusion, while a
   direct channel--tube certificate proves \(T13\perp R2\) and
   \(T12\perp L2\).  Exact interval--Bernstein replay preserves the
   \(L1,R1\) upper-middle losses;
3. the retained outer package proves only
   \[
   L0\Rightarrow p_1,\qquad R2\Rightarrow p_{14},
   \]
   together with the closed co-hit exclusions for \((p_1,p_2)\) in the
   presence of \(L0\), and \((p_{13},p_{14})\) in the presence of \(R2\).
   It deliberately makes no \(R0\Rightarrow p_2\) or
   \(L2\Rightarrow p_{13}\) claim;
4. a new correlated certificate replaces those failed single-point clauses
   by the weaker disjunctions
   \[
   R0\Rightarrow(p_2\text{ lost})\lor(p_1\text{ lost}),\qquad
   L2\Rightarrow(p_{13}\text{ lost})\lor(p_{14}\text{ lost});
   \]
5. three further certified geometric repairs recover exactly the charge
   missing from that relaxation:
   \[
   L0+R0\Rightarrow p_2\text{ unused},\qquad
   L2+R2\Rightarrow p_{13}\text{ unused},\qquad
   T13\Rightarrow p_{13}\text{ lost in addition to }p_{14};
   \]
6. the exact post-outer ledger checks the same 366,084 rows at four cumulative
   stages.  The failure counts are
   \[
   291\longrightarrow123\longrightarrow85\longrightarrow0,
   \]
   with minimum reserves \(-2,-1,-1,0\).  Thus the three repairs are not
   decorative strengthenings: together they close the weakened disjunctive
   ledger;
7. the theorem-level manifest audit checks that each geometric certificate
   has the target increment and the exact statement consumed by the ledger.
   It then combines \(U+R\ge E\) with \(E=U+R+1\), and compact attainment
   gives the displayed strict bound.

The standalone note doc/s17_perturbed_green_scaffold.tex gives the
deformation and unconditional proof.  The authoritative replay is
`make verify-s17-green-deformed-bound`.  The two lower-middle clauses and
their 8.4 MB certificate are not dependencies of this perturbative theorem.

There is also an independent, fully explicit but microscopic separation
obtained from the strict endpoint theorem.  Put
\[
 E_*:=2069535262282956258118913926535983.
\]
The normalized quadratic semialgebraic extraction proves
\[
 s(17)\ge
 \frac{19+\sqrt{3200+2^{-E_*}}}{17}
 >L_0+2^{-(E_*+11)}.
\]
This remains useful as an independent effectiveness argument, but the
deformed-scaffold theorem is incomparably stronger.

### Working numerical ceilings and next step

The full theorem replay now passes at \(\delta_*=481/250000\).  This lies only
about \(5.4\times10^{-8}\) below the first genuine endpoint-loss obstruction.
For the inherited \(T12\Rightarrow p_{13}\) lemma, the governing scalar root
is numerically bracketed by
\[
 0.001924054<\delta_{T12}<0.001924055,
\]
and at \(\delta=0.0019241\) an outward-interval witness has every relevant
strict slack positive.  Thus deeper subdivision of the same lemma cannot
produce a meaningful next rung.

The best next local attack is a correlated replacement.  A promoted
solver-free certificate proves, uniformly through \(\delta=1/200\),
\[
 L2+T13\Longrightarrow p_{13}\text{ is unused}.
\]
It retains the shared translations and all three pairwise separating-axis
conditions for the owner and the two empty squares.  All 512 branches close
in 78,462 nodes with minimum margin
\(4.61593764933\times10^{-6}\).  Exact centre/sign tests, solver-free replay,
byte-exact regeneration, and tamper rejection protect the corrected
certificate.  This can replace the unconditional extra
\(T13\Rightarrow p_{13}\) loss because every one of the 85 rows needing that
final repair contains \(L2\).  It is deliberately not yet wired into the
current theorem assembler: the remaining live task is to replace the
genuinely false inherited \(T12\Rightarrow p_{13}\) loss by a correlated
charge and then change both finite inputs together.

The first concrete post-ceiling candidate targets \(\delta=3/1000\), hence
side \(4.448208382054341\ldots\).  Its proposed two-part replacement is
\[
 \begin{split}
 T12&\Longrightarrow p_{12}\text{ lost or }p_{13}\text{ lost},\\
 L1+T12+(p_{13}\text{ singleton})
   &\Longrightarrow p_{10}\text{ unused}.
 \end{split}
\]
The exact finite ledger proves that these two statements, together with the
promoted \(L2+T13\) lemma, close every row.  Numerical probes support the
first statement through \(0.003\) but find a genuine three-square escape
between \(0.003\) and \(0.004\).  For the second, a \(T12\), singleton
\(p_{13}\)-owner, and separate \(p_{10}\)-owner can coexist at \(0.003\), so
the \(L1\) hypothesis is essential; inserting an \(L1\) square into the
tight parallel-owner escape produces large overlap.  These are working
claims, not certified theorem inputs.  The next proof task is an exact
multi-owner interval--Farkas treatment of both statements.

The old outer scalar is now a diagnosed dead end, not a live bottleneck.  Its
zero is rigorously bracketed by
\[
 \frac{712759441}{500000000000}
 <\delta_{\rm scalar}<
 \frac{712759441}{500000000000}+10^{-12}.
\]
The equal-orientation slack in the old \(R0\Rightarrow p_2\) argument is
actually negative at \(\delta=3/2000\), and scaffold inversion gives the same
failure for \(L2\Rightarrow p_{13}\).  Thus the obstruction is not interval
dependency or an overly coarse parameter box.  The live proof must retain the
new disjunctive clauses and post-outer repairs rather than trying to sharpen
the obsolete scalar implication.

The first structural ceiling of the present two-channel classification
occurs when the top chord ceases to dominate the next horizontal gap, at
increment \(0.00504806630295\), corresponding to side about
\(4.4502564484\).  Reaching or crossing that point requires new channel
packages or a refined classification.  Approaching \(4.6\) will then require
a different scaffold or a global stressed-route argument.

The orientation-free unavoidable-set search that plateaus near \(4.37\), and
the generic placement branch-and-bound plateau near \(4.416\), are not the
active line.  The stressed-route programme remains useful for a substantially
larger explicit improvement or an independent proof, but the next local rung
should come from extending the orientation-sensitive correlated certificates.

## Why excluding equality is enough

The packing optimum \(s(n)\) is attained.  Label the squares by their centers
and frame angles modulo \(\pi/2\).  Along a bounded minimizing sequence these
parameters lie in a compact set.  Containment is closed, and pairwise
interior-disjointness is closed because the separating-axis theorem expresses
it as a finite union of closed frame-axis inequalities.  A convergent
subsequence therefore gives an optimum packing.

The deformed-scaffold theorem proves that no seventeen-square packing exists
at side exactly \(L_0+\delta_*\).  Consequently

\[
 s(17)>L_0+\delta_*.
\]

Compactness alone would turn exclusion at \(L_0\) into the existence of some
positive improvement without naming it.  The deformation argument instead
excludes a chosen explicit larger side.  Independently, the companion
effective note starts from the endpoint theorem, normalizes a quadratic
semialgebraic optimum branch to 65 variables and 236 degree-two integer
polynomials, and applies the separation bound of
Jeronimo--Perrucci--Tsigaridas to give
\[
 s(17)\ge
 \frac{19+\sqrt{3200+2^{-E_*}}}{17}
 >L_0+2^{-(E_*+11)}.
\]
That second route is much weaker numerically but provides independent
effective provenance.

For the fallback route argument, suppose for contradiction that seventeen
squares pack at \(L_0\).  Freeze
their orientations and minimize the container side.  Green's lower bound
forces the frozen-frame minimum to remain exactly \(L_0\).  The established
minimum-side LP stress is supported on genuine physical contacts and has a
component joining opposite walls.  The augmented-work theorem then supplies
a simple opposite-wall route with augmented work
\(\widetilde W(P)\leq L_0\).  Its route lower bound forces exactly three or
four contact edges.  At the endpoint the theorem also gives

\[
 S_3+S_4\geq
 2-\frac{L_0-2}{\sqrt2}
 =\frac{15\sqrt2-12}{34}
 =0.27098\ldots>0.
\]

Thus every equality packing contains either a four-square or a five-square
physical route with selected owner-axis labels and a closed cheap-work
inequality.  No torque qualification is used in this reduction.

## Authoritative files

| Role | File or command |
| --- | --- |
| Proof-development archive | `doc/s17_four_center_kite_obstruction.tex` |
| Rendered archive | `make s17-kite-note` |
| Focused Green endpoint note | `doc/s17_green_defect_endpoint.tex` |
| Rendered Green endpoint note | `make s17-green-defect-note` |
| Effective numerical extraction note | `doc/s17_effective_lower_bound.tex` |
| Rendered effective note | `make s17-effective-note` |
| Full effective-bound replay | `make verify-s17-effective-lower-bound` |
| Semialgebraic encoding audit | `scripts/s17_effective_lower_bound.py` |
| Effective extraction tests | `tests/test_s17_effective_lower_bound.py` |
| Full proof-critical replay | `make verify-s17-green-endpoint` |
| Middle-domino replay | `make verify-s17-green-middle-domino` |
| Perturbed-scaffold note | `doc/s17_perturbed_green_scaffold.tex` |
| Rendered perturbed note | `make s17-perturbed-green-note` |
| Full unconditional perturbed-bound replay | `make verify-s17-green-deformed-bound` |
| Theorem-level dependency assembler | `scripts/s17_green_deformed_bound.py` |
| Theorem assembly tests | `tests/test_s17_green_deformed_bound.py` |
| Deformed boundary classification | `scripts/s17_green_deformed_classification.py` |
| Classification replay | `make verify-s17-green-deformed-classification` |
| Certified exact-correlated (T13) loss | `scripts/s17_green_t13_loss_correlated.py` |
| Exact-correlated (T13) loss certificate | `doc/certificates/s17-green-t13-loss-correlated.cert.json` |
| Legacy independent (T13) channel enclosure | `scripts/s17_green_t13_loss.py` |
| Certified exact-correlated (T12) loss | `scripts/s17_green_t12_loss_correlated.py` |
| Production (T12) compatibility entry point | `scripts/s17_green_t12_loss.py` |
| (T12) loss certificate | `doc/certificates/s17-green-t12-loss.cert.json` |
| Certified exact (L1+T12) closed co-hit exclusion | `scripts/s17_green_t12_l1_cohit_correlated.py` |
| (L1+T12) exact certificate | `doc/certificates/s17-green-t12-l1-cohit-correlated.cert.json` |
| Top-channel midpoint and counterexample audits | `make verify-s17-green-top-channel-cohits` |
| Direct uniform channel--tube certificate | `scripts/s17_green_top_channel_tube_direct.py` |
| Direct channel--tube certificate data | `doc/certificates/s17-green-top-channel-tube-direct.cert.json` |
| Retired coarse channel--tube audit | `scripts/s17_green_top_channel_tube_incompatibility.py` |
| Correlated perturbed upper-middle audit | `scripts/s17_green_upper_middle_correlated_range.py` |
| Exact deformation/nonedge audit and historical 69-row diagnostic | `scripts/s17_green_deformed_top_conditional_ledger.py` |
| Current post-outer ledger | `scripts/s17_green_post_outer_conditional_ledger.py` |
| Post-outer ledger replay | `make verify-s17-green-post-outer-ledger` |
| Disjunctive \(R0/L2\) replacement | `scripts/s17_green_r0_disjunctive_loss_correlated.py` |
| Disjunctive-loss certificate | `doc/certificates/s17-green-r0-disjunctive-loss-correlated.cert.json` |
| Simultaneous outer two-tube unused-point checker | `scripts/s17_green_l0_r0_p2_unused_correlated.py` |
| Two-tube unused-point certificate | `doc/certificates/s17-green-l0-r0-p2-unused-correlated.cert.json` |
| Extra \(T13\Rightarrow p_{13}\) loss checker | `scripts/s17_green_t13_p13_loss_correlated.py` |
| Extra-\(T13\)-loss certificate | `doc/certificates/s17-green-t13-p13-loss-correlated.cert.json` |
| Conditional \(L2+T13\Rightarrow p_{13}\) unused checker | `scripts/s17_green_l2_t13_p13_unused_correlated.py` |
| Conditional \(L2+T13\) certificate | `doc/certificates/s17-green-l2-t13-p13-unused-correlated.cert.json` |
| Conditional \(L2+T13\) replay | `make verify-s17-green-l2-t13-p13-unused` |
| Uniform deformed adjacent-tube replay | `make verify-s17-green-adjacent-threading-perturbation` |
| Uniform adjacent-tube certificate | `doc/certificates/s17-green-adjacent-threading-perturbation.cert.json` |
| Retained outer-package replay | `make verify-s17-green-deformed-outer-packages` |
| Retained outer-package checker | `scripts/s17_green_deformed_outer_retained.py` |
| Retained outer-package certificate | `doc/certificates/s17-green-deformed-outer-retained.cert.json` |
| Historical old-package range checker | `scripts/s17_green_deformed_outer_correlated_range.py` |
| Deformed carrier-sharing replay | `make verify-s17-green-deformed-carrier-graph` |
| Deformed carrier-sharing audit | `scripts/s17_green_deformed_carrier_graph.py` |
| Proof-facing state map | `doc/s17_lower_bound_research_state.md` |
| Exact Green geometry audit | `make verify-s17-green-near-triangulation` |
| Adjacent-tube certificate replay | `make verify-s17-green-adjacent-threading` |
| Adjacent-tube certificate | `doc/certificates/s17-green-adjacent-threading.cert.json` |
| Exact Green-defect charge ledger | `scripts/s17_green_defect_charge_ledger.py` |
| Green-defect ledger tests | `tests/test_s17_green_defect_charge_ledger.py` |
| Boundary-carrier geometry and ledger replay | `make verify-s17-green-boundary-ledger` |
| Boundary-carrier geometry audit | `scripts/s17_green_boundary_carriers.py` |
| Boundary-extended charge ledger | `scripts/s17_green_boundary_charge_ledger.py` |
| Certified second outer-loss replay | `make verify-s17-green-r0-outer-loss` |
| Second outer-loss certificate | `doc/certificates/s17-green-r0-outer-loss.cert.json` |
| Second outer-loss checker | `scripts/s17_green_r0_outer_loss.py` |
| Final lower-middle certificate | `doc/certificates/s17-green-l1-lower-residual.cert.json` |
| Final lower-middle checker | `scripts/s17_green_l1_lower_residual.py` |
| Final lower-middle tests | `tests/test_s17_green_l1_lower_residual.py` |
| Upper-middle projection checker | `scripts/s17_green_l1_upper_projection.py` |
| Conditional unavoidable-set checker | `tools/packing_search/src/bin/certify-unavoidable.rs` |
| Exact common-\(45^\circ\) outer-manifest checker | `scripts/s17_common45_outer_manifest.py` |
| Outer-manifest unit tests | `tests/test_s17_common45_outer_manifest.py` |
| Endpoint four-route input | `s_witnesses/unavoidable_inputs/s17-endpoint-four-chain-diagonal-twelve-point.json` |
| Endpoint four-route certificate | `s_witnesses/unavoidable/s17-endpoint-four-chain-diagonal-twelve-point.cert.json` |
| Endpoint replay | `make verify-s17-endpoint-four-chain-diagonal` |
| Shallow-V companion input | `s_witnesses/unavoidable_inputs/s17-endpoint-shallow-v-companion-eleven-point.json` |
| Shallow-V companion certificate | `s_witnesses/unavoidable/s17-endpoint-shallow-v-companion-eleven-point.cert.json` |
| Shallow-V companion replay | `make verify-s17-endpoint-shallow-v-companion` |

The long TeX file is an archive of proved lemmas, exact countermodels, finite
case analyses, and live reductions.  It is not a linear proof.  This document
is the entry point for the present project.  Files under `continuity-work/`
are historical diagnostics from a different research project; they are not
the home of the \(s(17)\) project and are not authoritative for its current
strategy.

## Established theory

The following pieces are rigorous.  The Green lemmas are in the focused TeX
note, while the finite audits and ledgers are in the listed replay scripts.

| Result | Exact role here |
| --- | --- |
| Common-frame exclusion | Seventeen common-frame squares do not fit, with reserve through side \(4.6018\).  This is a useful terminal, but not a promotion theorem from nearly common frames. |
| Sixteen-point defect bookkeeping | For any sixteen marked points and any seventeen interior-disjoint squares, if \(E\) squares contain no marked point, \(U\) points are unused, and \(R\) is the total excess point incidence in multi-point squares, then \(E=U+R+1\).  The union of unused points and points in multi-point squares has size at most \(2E-2\). |
| Matching refinement of the defect budget | If \(B\) is the lost-point set and \(\Gamma\) contains a possible co-hit edge from every multi-point square, then \(U+R\geq |B|-\nu(\Gamma[B])\).  This lets the finite charge table account exactly for two forced losses coalescing in one double-hit square. |
| Strict six-defect classification | Every contained unit square which avoids all sixteen scaffold points even on its boundary has centre in an exact eighteen-face triangulation and is threaded by one of precisely six near-unit defect edges.  The exact replay checks 18 faces, 33 edges, and the six long edges. |
| Same- and adjacent-tube exclusion | A defect segment of length \(d<2\) cannot thread two disjoint unit squares.  An exact unit-rhombus chart plus a 64-box outward-rounded certificate proves that adjacent defect edges cannot thread disjoint empty squares; the tightest certified separating-axis reserve exceeds \(0.0266\). |
| Exact boundary-carrier classification | Every non-tube empty square has one of 23 carrier pairs on its boundary.  An exact tangent audit of 17 mesh and 10 wall-diamond realizations leaves only six compatible shared-endpoint pairs.  Carrier labels do not repeat, their endpoint graph is a forest, and all carrier endpoints are unused. |
| One-sided closed doubleton exclusion | A square threaded by \(L0=p_1p_5\) prevents every disjoint contained square whose closed set contains both \(p_1,p_2\), even with additional scaffold hits.  Half-turn gives the \(R2\), \(p_{13},p_{14}\) case. |
| Boundary-extended finite ledger | Exact \(\mathbb Q(\sqrt2)\) matching over 10,339 carrier sets and 25 tube cases checks 258,475 rows.  Before geometric conflict removal there are 286 deficits, all using \(L0+(1,2)\), \(R2+(13,14)\), or both.  The closed doubleton theorem removes exactly these; the remaining 183,875 rows have no deficit. |
| Endpoint outer wall-loss clauses | At \(\delta=0\), the analytic theorem \(L0\Rightarrow p_1\) and its half-turn \(R2\Rightarrow p_{14}\) use one excluded neighbour and bottom containment.  The endpoint second class \(R0\Rightarrow p_2\), \(L2\Rightarrow p_{13}\) reduces to eight explicit LP slacks on two triangular angle domains.  Its later failure under deformation does not affect the endpoint theorem. |
| Lower middle-domino clause | Exact first-carrier pruning reduces 192 branches to 64.  Five disjoint analytic/Bernstein families remove 32; eleven outward interval--Farkas trees exclude the residual 32, proving \(L1\Rightarrow(p_5\lor p_2)\).  Half-turn gives \(R1\Rightarrow(p_{10}\lor p_{13})\). |
| Upper middle-domino clause | Structural Bernstein pruning, strict owner-axis rules, and exact projection chains reduce 384 branches to zero, proving \(L1\Rightarrow(p_9\lor p_{12})\).  Half-turn gives \(R1\Rightarrow(p_6\lor p_3)\). |
| Endpoint exclusion and strict bound | The unconditional carrier/tube matching ledger demands \(U+R\ge E\), contradicting \(U+R=E-1\).  Thus no packing exists at side \(L_0\); compact attainment proves \(s(17)>L_0\). |
| Effective numerical separation | Supporting-wall normalization, connected-component chamber recovery, and rigid rotational stationarity reduce an optimum branch to at most 65 variables and 236 quadratic integer polynomials of height 150.  The exact Proposition 10 coefficient envelope gives \(s(17)\ge(19+\sqrt{3200+2^{-E_*}})/17>L_0+2^{-(E_*+11)}\). |
| Deformed Green scaffold | For \(0\le\delta\le\delta_*\), the exact unit-circle deformation fills side \(L_0+\delta\) horizontally and leaves only top slack \(2\delta<\eta<4\delta\).  Only the two unit top gaps create new channel labels.  Their common chord midpoint proves one-square-per-label and the two endpoint-pair closed co-hit exclusions. |
| Deformed boundary classification | At \(\delta=\delta_*\), every contained Green-empty square, allowing scaffold contacts on its boundary, is an old defect tube, an old carrier, or a closed \(T12/T13\) channel.  The exact audit preserves the 18-face triangulation, 17 unit edges, and six defects and leaves only the two unit top gaps as channels. |
| Certified inherited top losses | At \(\delta=\delta_*\), exact elimination of each channel triangle followed by outward-interval Farkas trees proves \(T13\Rightarrow p_{14}\) lost and \(T12\Rightarrow p_{13}\) lost. |
| Corrected conditional top co-hit | The unconditional deletion \(T12\Rightarrow\neg(9,13)\) is false.  Exact support elimination for both the T12 channel triangle and the central L1 centre rectangle proves the relaxation actually needed: with both an \(L1\) square and a \(T12\) square present, no third disjoint square has closed set containing \(p_9,p_{13}\). |
| Perturbed channel--tube exclusions | Exact elimination of the channel triangle and tube translations proves \(T13\perp R2\) and \(T12\perp L2\) uniformly through \(\delta=1/200\), with every directed overlap greater than \(1/50\). |
| Perturbed upper-middle stability | A pinned owner-axis ledger, exact \(\mathbb Q(\sqrt2)\)-interval Bernstein replay, a correlated tangent derivative, and analytic nonstrict identities prove through \(\delta_*\) that \(L1\Rightarrow(p_9\lor p_{12})\) lost and \(R1\Rightarrow(p_6\lor p_3)\) lost.  The right clause uses its own local reflection, not the broken perturbed half-turn. |
| Deformed same/adjacent tubes | A uniform unit-rhombus certificate covers all four adjacent pairs and has strictly negative largest separating-axis gap at \(\delta_*\).  The same-segment chord argument also retains positive reserve.  Thus the old 25 tube cases remain exhaustive. |
| Retained deformed outer package | Uniform proofs retain exactly \(L0\Rightarrow p_1\), \(R2\Rightarrow p_{14}\), and the two closed-doubleton exclusions.  This package deliberately omits the failed single-point \(R0\) and \(L2\) losses. |
| Disjunctive outer replacement | A correlation-preserving interval--Farkas certificate proves \(R0\Rightarrow(p_2\text{ lost})\lor(p_1\text{ lost})\).  Exact scaffold inversion gives \(L2\Rightarrow(p_{13}\text{ lost})\lor(p_{14}\text{ lost})\). |
| Post-outer geometric repairs | Separate certificates prove \(L0+R0\Rightarrow p_2\) unused, its inverted \(L2+R2\Rightarrow p_{13}\) unused form, and the extra loss \(T13\Rightarrow p_{13}\) in addition to its inherited \(p_{14}\) loss. |
| Future conditional \(L2+T13\) repair | A standalone solver-free certificate, uniform through \(\delta=1/200\), proves that simultaneous \(L2\) and \(T13\) empty squares force \(p_{13}\) unused.  Its 512 SAT branches retain all three pairwise separations and close with minimum margin \(4.61593764933\times10^{-6}\).  It is ready to replace the extra unconditional \(T13\) loss once the failing \(T12\) branch also has a sound replacement. |
| Deformed carrier graph | Seventeen mesh and eight wall tangent types yield five necessary shared-label pairs, a subset of the old six-pair over-relaxation.  Tangential slide does not affect inward normals or the common open carrier segment.  All 10,339 conservative sets are path forests with endpoint surplus at least one. |
| Post-outer deformed ledger | With the disjunctive \(R0,L2\) clauses, the four cumulative stages have failure counts \(291\to123\to85\to0\) over the same 366,084 rows.  The three certified repairs are added in the order \(L0+R0\), \(L2+R2\), then extra \(T13\) loss. |
| Concrete deformed bound | The theorem assembler checks ten certificate manifests against the ledger and replays the complete chain.  The ledger forces \(U+R\ge E\), contradicting \(E=U+R+1\).  Compact attainment therefore gives \(s(17)>L_0+481/250000=4.447132382054341\ldots\). |
| Minimum-side physical stress | After freezing frames and minimizing the side, a normalized LP stress is supported only on physical contacts, and some positive-stress component joins opposite walls. |
| Augmented route work | At \(L_0\), some labelled scalar-flow route satisfies \(\widetilde W(P)\leq L_0\), hence has three or four contact edges. |
| Four-route monotonicity | Every four-square opposite-wall physical route at \(L\geq L_0\) advances strictly across the container and its union is an ordered compact crosscut. |
| Four-route charts | After finite chirality, owner-axis, and sign choices, the family at fixed \(L\) lies in compact semianalytic charts of dimension at most seven. |
| Common-diagonal endpoint chart | The complete fixed-\(45^\circ\) branch at \(L_0\) reduces, modulo container symmetries, to three compact polyhedral charts of dimension at most three.  Nonconsecutive disjointness is automatic and every route has \(\widetilde W=5/\sqrt2<L_0\). |
| Positive-stress companions on the diagonal chart | The positive-contact component containing a common-\(45^\circ\) four-route has at least two further squares.  For every stress sign word, one actual companion is forced in the union of just two directed contact families: the left endpoint in one vertical direction, or the first sign-switch square (the right endpoint for a constant word) in the opposite direction.  Route plus one companion has finite charts of dimension at most five and needs only eleven transversal points. |
| Directed companion overhit criteria | If a weighted point set gives every route-compatible outsider weight at least \(1\), every member of a forced companion family weight at least \(1+\delta\), and has total weight \(W<13+\delta\), then there are at most twelve outsiders.  The two-site disjunction may use two different weighted systems, one per branch: if the first companion exists use its system, and otherwise stress forces the second.  Thus no single system must overhit the union. |
| Arbitrary-axis slope ledger | At any horizontal positive-flow route vertex, exact force balance relates incoming and outgoing horizontal flow, selected-axis slope, wall reactions, and off-route contact force.  Away from vertical walls, a slope increase demands bottom load and a slope decrease demands top load unless a directionally constrained companion is present; endpoint analogues and zero/vertical-axis degeneracies are explicit. |
| Conditional transversal verifier | Given fixed points and interval-uncertain obstacle squares, outward-rounded interval enumeration proves that every compatible outsider overlaps an obstacle or strictly contains a point. |
| Exact outer-cover foundation | The committed manifest checker exactly verifies all 14 tetrahedra covering the three common-\(45^\circ\) route polytopes, exact edge-split child coverage, radical-to-decimal obstacle enclosures, SHA-bound terminal inputs and certificates, strict point hits, and terminal replay.  It deliberately rejects companion leaves until their universal branch quantifier is represented. |
| Torque-qualified trichotomy | If a compatible actual-point torque stress exists, short routes create ears, extra wall load, or an isolated five-square path.  This remains useful only as a fallback because its universal nonsmooth torque bridge is open. |

Two qualifications are important.

- The crosscut theorem alone does not bound the two complementary capacities.
  Nonconsecutive tangencies can create pockets.  A conditional transversal
  over the full compatible-outsider domain avoids this topological gap.
- Positive-flow route families are not closed when a multiplier tends to
  zero.  The outer computation must include the zero-flow boundary strata.
  Covering all physical opposite-wall chains is the easiest safe domain; the
  sharper domain is the closure of the labelled cheap-route inequalities.

For a route \(R\), let \(\nu(R)\) be the maximum number of further packed
squares interior-disjoint from its route squares.  It is sufficient to prove
the following only for the closed labelled route families satisfying the
augmented-work inequality:

\[
 \nu(R)\leq12\quad\text{for every cheap four-square route},
 \qquad
 \nu(R)\leq11\quad\text{for every cheap five-square route}.
\]

Covering every physical route is a simpler but stronger sufficient theorem.
The first outer implementation should retain the cheap-work inequality unless
doing so makes the chart verification materially harder.

## Certified local evidence

### Endpoint straight-diagonal four-route

Put

\[
 d_0=\frac{L_0-\sqrt2}{3},\qquad
 e_0=\frac{4\sqrt2-L_0}{3},
\]

and take four common-\(45^\circ\) squares with centers

\[
 C_i^0=\left(\frac1{\sqrt2}+i d_0,
 L_0-2\sqrt2+i e_0\right),\qquad 0\leq i\leq3.
\]

These form an exact left-right physical contact route.  The committed
twelve-point interval certificate proves more than terminality of this one
configuration: each obstacle center coordinate and each obstacle angle may
vary independently by \(0.02\) around the decimal nominal data.  The TeX
bridge proves that the open box of radius \(19/1000\) around the exact radical
chain lies inside that certified obstacle box.  Every further square then
contains one of twelve points strictly in its interior, so the packing has at
most sixteen squares.

The verifier uses the rational enclosing side \(4.44521>L_0\), strict point
half-width \(0.49\), and 16,035 interval boxes.  Replay it with

~~~bash
make verify-s17-endpoint-four-chain-diagonal
~~~

A scratch robustness pilot certified the same motif in a container more than
\(0.0229\) above \(L_0\), with center and angle radii \(0.023\).  This larger
artifact is not promoted; its role is diagnostic.  It shows that local
terminal capacity is not balanced on a numerical knife-edge.

### Whole-chart diagnostics and the forced companion

The three exact common-diagonal polytopes have respectively 6, 8, and 8
labelled vertices, falling into five geometric symmetry classes.  An
obstacle-aware CEGAR pilot gives the following picture.

- Twelve-point fixed-obstacle certificates were found at an interior point
  of every sign chamber and at one of the five vertex classes.  A second
  vertex has a promising twelve-point sampled candidate but is not certified.
- The remaining three classes are much harder for a *point transversal*: even
  thirteen or fourteen optimized points leave small sampled gaps in the
  hardest runs.  All are wall or corner degeneracies, rather than chart
  interiors.
- Direct packing searches nevertheless found no thirteen compatible
  outsiders at any of the 22 vertices or three interior samples.  The
  closest shallow-V case appears to stop far below unit outsider side.  This
  is heuristic evidence only; it says that transversal difficulty need not
  reflect actual packing capacity.
- Dense three-dimensional outsider samples miss lower-dimensional obstacle
  tangencies.  Feeding exact failure midpoints from the interval verifier
  back into the point optimizer was necessary even in cases which ultimately
  certified.  Any production search must therefore use verifier-driven
  CEGAR, not random sampling alone.

Stress equilibrium explains why the hard vertices are special.  More
strongly, fix the selected-sign word and let \(j\) be its first switch, or
\(j=3\) for a constant word.  The route always has a direct companion either
at \(Q_0\), with vertical force sign opposite to \(\sigma_0\), or at \(Q_j\),
with the opposite force direction.  If neither existed, those two route
squares would have to lie on opposite horizontal walls, contradicting the
strict route-span bound.  Thus every common-diagonal route has a uniformly
two-site directed companion alternative.  Globally the positive-contact
component contains at least two squares outside the route.

At the hardest shallow-V vertex, the sign switch forces an upward companion
at the raised route square.  A pilot over arbitrary-frame physical contacts
found a nontrivial such companion for which eleven points have already been
rigorously certified against the five obstacles even when every obstacle
center and angle varies independently by \(0.000234375\) (10,535 interval
boxes).  Thus the extra obstacle removes the apparent point-count obstruction
on one genuine open contact patch.  Replay it with

~~~bash
make verify-s17-endpoint-shallow-v-companion
~~~

The remaining task on this fallback branch is a cover of *all* allowed
companions, not evidence that eleven points can work.  One need not
necessarily introduce the companion as a fifth interval obstacle.  For each
directed family, a weighted hitting system of total weight \(W\) which hits
every compatible outsider by at least
\(1\) and every companion in that family by at least \(1+\delta\) suffices
when \(W-\delta<13\).  The two systems may differ: if the first contact
exists, use its system; otherwise stress forces the second contact and its
system applies.  The actual companion pays the extra charge, while disjoint
interiors prevent any point weight from being spent twice.  This is the
preferred lower-dimensional hard-leaf test.

Initial sampled weighted LPs are inconclusive.  Without a continuous
adversarial outsider oracle they collapse to \(\delta=0\) and exploit holes
between samples; such solutions are not evidence for the criterion.  The
next pilot must impose a positive bonus and alternate exact or locally
optimized outsider and companion counterexamples with the weight solve.
An independent packing pilot tested 25 admissible upward-companion branches
at this vertex and found no arrangement of twelve further unit squares.  Its
weakest branch admits twelve outsiders of side \(0.895\), but continuation
already fails near \(0.900\).  These scale figures are heuristic and are used
only to prioritize the cover.

### Five-square elbow

The archive also contains an exact common-diagonal five-square wall-elbow
terminal with eleven points, replayed by

~~~bash
make verify-s17-diagonal-wall-elbow
~~~

A scratch endpoint pilot enlarged its independent center and angle radii to
\(0.01\) in a container about \(0.02\) above \(L_0\).  This elbow belongs to
the torque-qualified adjacent-wall branch; it is not by itself a cover of
the general five-square opposite-wall route family.

These computations support one conclusion: the local checker already has
ample power near the known motifs.  The missing object is a complete outer
cover of route space.

### Route-conditioned half-disk capacity

There is a useful intermediate relaxation which does not discard the route's
orientation data.  Keep the actual four route squares as obstacles, but
replace every outsider square by its open inscribed disk of radius \(1/2\).
The disks are contained, pairwise interior-disjoint, and interior-disjoint
from the route.  Consequently, if thirteen such disks cannot fit around a
route \(R\), then \(\nu(R)\leq12\).

At the hardest class-4 vertex of the exact common-diagonal chart, nine
independent long numerical searches converge to the same largest common
radius

\[
 r_*=0.49827021987936\ldots<\frac12.
\]

The apparent optimum has one disk in a small bottom pocket, two slack side
ear disks, and a rigid symmetric ten-disk upper core.  The core reduces to
two scalar contact equations; at \(r=1/2\) the final forced contact misses by
about \(0.01493\).  This is only numerical evidence.  The hard missing lemma
is global: twelve disks in the main component must have the observed
occupancy and order.  A generic exact nonlinear solve already times out on
the easier twelve-disk feasibility instance, so the promising proof route is
a finite pocket/order analysis followed by exact radical inequalities, not
an unrestricted nonlinear certificate.

## Completed primary proof: Green-defect charge

Index the natural radical scaffold row-by-row from \(p_0\) to \(p_{15}\).
Its six slightly long inter-row edges are

\[
 p_1p_5,\ p_2p_6,\ p_5p_9,\ p_6p_{10},\
 p_9p_{13},\ p_{10}p_{14}.
\]

They form two chains of three tube labels, and all have exact length

\[
 d=\sqrt{\frac{40-16\sqrt2}{17}}
   =1.010898930\ldots.
\]

The global strict classification is now proved without an orientation grid.
A boundary-section fence puts the centre of every contained square strictly
avoiding the scaffold in the rectangle spanned by the outer scaffold points.
That rectangle has an exact eighteen-face triangulation with 33 edges; the
six displayed edges are its only edges longer than one.  A short-leg triangle
lemma then forces the unique long edge of the centre-containing face to cross
opposite square sides.  The exact symbolic audit is replayed by
`make verify-s17-green-near-triangulation`.

A threaded edge contains the whole square chord.  Since that chord has length
at least one and \(d<2\), one edge cannot thread two interior-disjoint squares.
Adjacent edges are also incompatible.  Each is the short diagonal of a unit
rhombus; the other two rhombus vertices give a two-coordinate centre chart,
and all four separating-axis gaps reduce to two sine parameters.  The
committed \(8\times8\) outward-rounded certificate gives upper gaps below
\(-0.0266\) and is replayed by `make verify-s17-green-adjacent-threading`.

The boundary-contact branch is now closed exactly.  A closed version of the
short-leg face lemma and equality analysis in the four boundary fences assign
every non-tube hole one of seventeen unit mesh carriers or six additional
column-wall carriers.  Horizontal wall diamonds duplicate four mesh-pair
labels, so the geometric audit retains 27 realizations but only 23 labels.
Relative-side tangent compatibility leaves six possible shared-endpoint
pairs.  A fixed carrier cannot repeat because its open segment would lie in
both square interiors.  The selected carrier graph is therefore a forest of
paths, and all of its endpoints are unused by every packed-square interior.
The exact geometry is replayed by
`make verify-s17-green-boundary-ledger`.

For a hypothetical seventeen-packing, let \(h(S)\) be the number of scaffold
points in the interior of a packed square.  Put

\[
 E=\#\{S:h(S)=0\},\qquad
 U=16-\sum_S h(S),\qquad
 R=\sum_{S:\,h(S)\geq1}(h(S)-1).
\]

Interior disjointness ensures that a scaffold point is counted at most once,
and direct algebra gives \(E=U+R+1\).  Call a scaffold point *lost* if it is
unused or belongs to a square with at least two scaffold points.  Since
\(h\leq2(h-1)\) for \(h\geq2\),

\[
 \#\{\text{lost points}\}\leq U+2R\leq2E-2.
\]

It therefore suffices to force \(2E-1\) distinct lost points from the \(E\)
empty-square tube labels.  More sharply, if \(B\) is the lost-point set and
\(\Gamma\) is a graph containing a possible co-hit pair from every
multi-point square, then the matching lemma gives

\[
 U+R\geq |B|-\nu(\Gamma[B]).
\]

At the endpoint \(\delta=0\), the six wall-directed loss rows are all
rigorous.  The outer clauses are

\[
 L0\Rightarrow p_1,\quad R0\Rightarrow p_2,\quad
 L2\Rightarrow p_{13},\quad R2\Rightarrow p_{14}.
\]

The first symmetry class is analytic.  The second reduces to eight explicit
two-angle LP slacks and an outward-rounded certificate with 23,486 leaves.

For the lower middle disjunction

\[
 L1\Rightarrow (p_5\text{ lost})\lor(p_2\text{ lost}),
\]

the contrary configuration is one threaded empty square and two singleton
squares.  Closed point-complement branches and separating axes give 192
fixed-angle translation LPs.  Exact first-carrier pruning leaves 64.  Five
disjoint analytic/Bernstein theorem families remove 32; the remaining 32
partition into five multiplicity-four and six multiplicity-two relaxations.
Their committed interval--Farkas trees retain all six translation residuals,
support them against explicit boxes, and prove a strictly negative common
slack on every leaf.  Half-turn gives

\[
 R1\Rightarrow (p_{10}\text{ lost})\lor(p_{13}\text{ lost}).
\]

The upper middle disjunction starts with 384 branches.  Structural Bernstein
pruning leaves 80, owner and unit-neighbour rules leave 44, and exact
projection chains exclude all 44.  This proves

\[
 L1\Rightarrow(p_9\text{ lost})\lor(p_{12}\text{ lost}),
 \qquad
 R1\Rightarrow(p_6\text{ lost})\lor(p_3\text{ lost}).
\]

The remaining global subtlety is coalescence of two forced losses in one
multi-point square.  The closed doubleton theorem says that an \(L0\)-threaded
empty square prevents every disjoint contained square whose closed set
contains both \(p_1,p_2\), even with additional scaffold hits.  Half-turn
gives the \(R2,p_{13},p_{14}\) theorem.  These justify the only two exceptional
edge deletions in the matching graph.

The boundary-extended replay enumerates 10,339 conservative carrier sets and
all 25 tube rows, including the no-tube row.  Its 258,475 combined rows reduce
to 183,875 geometrically valid rows after the two tube--carrier conflicts are
removed, and every valid row demands at least \(E\) charge slots.  This
contradicts \(U+R=E-1\), excluding a packing at side \(L_0\).  Compact
attainment proves the strict theorem.

The complete deterministic replay is

~~~bash
make verify-s17-green-endpoint
~~~

The global orientation problem, boundary contacts, tube collisions,
doubleton deletion, all wall-loss clauses, and the finite matching ledger are
therefore established theory rather than future work.

## Retained fallback for a larger quantitative improvement: stressed-route capacity

### 1. Build the outer four-route verifier

The fixed-\(45^\circ\) initial domain is now exact.  Its three sign
representatives are \((+,+,+)\), \((+,+,-)\), and \((+,-,+)\).  In each,
the three nonnegative contact-rise parameters have fixed sum

\[
 \eta=\frac{56-19\sqrt2}{34}<1,
\]

and one vertical translation is cut out by explicit linear containment
inequalities.  This is a three-dimensional polytope, not merely a sampled
parameterization.  Its exact theorem is
`prop:kite-endpoint-common-diagonal-staircase-chart` in the proof archive.

For the outer implementation, write \(e=\eta\), \(h=w-e\), use coordinates
\((a_0,a_1,\zeta_0)\), and order the vertices as follows:

\[
\begin{array}{c|l}
(+,+,+) & (0,0,0),(0,0,h),(0,e,0),(0,e,h),(e,0,0),(e,0,h),\\
(+,+,-) & (0,0,e),(0,0,w),(0,e/2,0),(0,e,0),(0,e,h),
       (e/2,0,0),(e,0,0),(e,0,h),\\
(+,-,+) & (0,0,0),(0,0,h),(0,e/2,w),(0,e,e),(0,e,w),
       (e/2,e/2,0),(e,0,0),(e,0,h).
\end{array}
\]

With zero-based indices in these rows, exact triangulations are

\[
\begin{array}{c|l}
(+,+,+) & 0135,\ 0235,\ 0245,\\
(+,+,-) & 0147,\ 0235,\ 0347,\ 0356,\ 0367,\\
(+,-,+) & 0135,\ 0156,\ 1247,\ 1347,\ 1357,\ 1567.
\end{array}
\]

Indeed, in coordinates \((x,y,z)=(a_0,a_1,\zeta_0)\), the facet descriptions
are

\[
\begin{aligned}
P_{+++}&=\{x,y\geq0, x+y\leq e, 0\leq z\leq h\},\\
P_{++-}&=\{x,y\geq0, x+y\leq e, z\geq0,
 z+2x+2y\geq e, z+x+y\leq w\},\\
P_{+-+}&=\{x,y\geq0, x+y\leq e, z\geq0,
 z+x-y\geq0, z+x\leq w, z-2y\leq h\}.
\end{aligned}
\]

Exact determinants separate every pair of tetrahedron interiors, and their
volume sums are respectively

\[
 \frac{e^2(3-2e)}2,\qquad
 \frac{e^2(12-7e)}8,qquad
 \frac{e^2(9-5e)}6,
\]

which agree with direct integration of these facet descriptions.  The
committed outer-manifest checker independently verifies the vertex lists,
facets, pairwise interior separation, exact volumes, and all fourteen
tetrahedra rather than treating this prose as a certificate.

Use the established contact parametrization.  A chart records four frame
angles, three transverse contact parameters, and one initial transverse
coordinate, subject to one wall-closure equation.  Finite choices record
chirality, owner axis, support signs, and nonconsecutive separating axes.
Retain the selected-axis expression for \(\widetilde W(P)\leq L_0\); it is
valuable geometric information, not merely a stress multiplier.

For every chart cell, a proof-producing driver should:

1. reject it by interval containment, contact closure, or nonconsecutive
   separation when possible;
2. enclose each of the four obstacle centers and angles;
3. find twelve candidate hitting points for the compatible outsiders;
4. invoke the existing outward-rounded conditional checker;
5. if that fails on a cell with a fixed stress sign word, search separately
   for two weighted base covers, each with an extra \(\delta\) hit on one of
   the two directed companion families;
6. if the overhit charge fails, enumerate *all* stress-forced companion
   contact branches, add the companion as a fifth obstacle, and search for
   eleven points;
7. subdivide if either geometry or terminality is unresolved;
8. emit a manifest whose child cells cover the exact initial chart and whose
   leaves reference replayable interval certificates.

The checker now accepts per-obstacle rectangular center radii and angle
radii, in addition to the legacy common radii.  Since every fixed-diagonal
route center is affine in the chart parameters, its exact coordinate range
over a parameter simplex is attained at a vertex; no common worst-case
\(L^\infty\) radius is needed.  The three initial polytopes have exact
triangulations into 3, 5, and 6 tetrahedra.  Longest-edge bisection gives an
especially simple auditable outer tree: each child pair covers its parent
simplex exactly.

The exact manifest layer is implemented.  It SHA-binds each terminal input
and certificate, checks its independently derived route-center enclosure,
requires at most twelve strict hitting points and no hidden half-plane
restriction, and replays the certificate by default.  At present it accepts
only bare-route terminals.  It intentionally rejects a companion terminal
because one favourable fifth obstacle does not discharge the universal
companion quantifier.  The missing verifier primitive is either the weighted
two-site overhit condition or a manifest node covering every companion
branch.

A scratch obstacle-aware CEGAR optimizer now exists and has exposed the
correct boundary cases, but it is not yet a proof-producing outer driver.
The production version should treat the interval verifier's failure midpoint
as the primary separation oracle.  For an overhit leaf, it may use separate
systems for the two directed companion families, but must certify
\(W-\delta<13\) for each; a sampled LP with \(\delta=0\) is merely an
ordinary, incomplete base cover.  For an explicit companion branch, use its frame angle
and normalized transverse contact coordinate as the two extra parameters and
retain the force-direction sign supplied by the stress theorem.

The initial chart domain must include all degeneracies: common-frame
edge--edge contacts, vertex contacts, contacts with more than one valid owner
axis, nonconsecutive route contacts, endpoint contact with adjacent walls,
and internal wall contacts.  A route is simple but need not be induced.  It
is safe for several labelled charts to cover the same degenerate geometry.

Start with a hybrid cover of the exact common-\(45^\circ\) polytope: bare
twelve-point leaves in its easy interior, weighted two-site leaves where
possible, and universally covered route-plus-companion eleven-point leaves
on the remaining hard cells.  It is small enough to expose schema and
quantifier errors, but broad enough that success would be a real theorem
rather than another local patch.  Next use the established arbitrary-axis
slope ledger while allowing one, two, and finally all four frame angles to
vary.

### 2. Add the five-route chart theorem

Write the analogue of the four-route contact-chart proposition.  Before
symmetry reduction it should have five frame angles, four transverse contact
parameters, and one initial transverse coordinate, minus wall closure: at
most nine dimensions.  Verify this dimension and every degenerate
common-frame face explicitly rather than treating it as an implementation
assumption.

Only after the four-route outer machinery is reliable should it be applied to
five routes with eleven points.  A counterexample admitting twelve outsiders
would be useful: it would prove that positive-stress or torque data must be
retained instead of trying to certify all physical chains.

## Completed quantitative proof: deformed Green scaffold

The universal semialgebraic separation theorem supplies an independent but
microscopic increment.  The quantitative Green deformation instead preserves
its orientation-sensitive geometry over \([L_0,L_0+\delta_*]\) and gives the
useful-scale theorem stated at the top of this document.

A direct perturbation audit gives a better use of the same scaffold family.
With row step \(t\), shear \(u\ge0\), and \(t^2+u^2=1\), the fenced spans are
\[
 V(t)=2\sqrt2-1+3t,\qquad
 H(t,u)=2\sqrt2+2+u-t.
\]
They agree at \(t_0=(12+2\sqrt2)/17\).  Their opposite monotonicities mean
that the endpoint minimizes their maximum; they do not prevent using a
nearby parameter in a slightly larger square.  For
\(0\le\delta\le\delta_*\), put
\[
 w_0=\frac{6\sqrt2-15}{17},\qquad w=w_0+\delta,\qquad
 p=\sqrt{2-w^2},\qquad
 u=\frac{p+w}{2},\quad t=\frac{p-w}{2}.
\]
Then \(t^2+u^2=1\) and
\[
 H(t,u)=L_0+\delta.
\]
Keep the bottom fence fixed.  The left, right, and bottom fences remain
exact, while the sole top excess is
\[
 \eta=L_0+\delta-V(t)=\delta+3(t_0-t),\qquad
 2\delta<\eta<4\delta.
\]
The old triangulation retains exactly the same six defect labels.  Only the
two top unit gaps can host new wall channels.

For a top channel, write
\[
 r=\cos\theta-\sin\theta,\qquad
 p_Q=\sqrt{2-r^2},\qquad
 \kappa=\frac{1-r^2}{2}.
\]
If \(\tau\ge0\) is its wall slack, exact chord geometry gives
\[
 0\le \tau+
 r^2\left(\frac12-\frac1{\sqrt2+p_Q}\right)\le\eta,
 \qquad
 r^2\le(6+4\sqrt2)\eta.
\]
The chord deficit is
\[
 1-\ell=
 \frac{\eta-\tau-
 r^2\left(\frac12-\frac1{\sqrt2+p_Q}\right)}{\kappa}.
\]
Thus the two endpoint clearances and the angle still form a three-scalar
chart.  At \(\delta=\delta_*\), the exact audit gives
\(|r|<0.215928<27/125\).

The two top-loss proofs now retain this chart rather than enclosing channel
centre and orientation independently.  Put
\[
 h=\eta-A(r),\qquad 0\le y\le h,\qquad |\zeta|\le y/\kappa.
\]
For fixed channel and owner angles, \(y,\zeta\) occur only in the selected
separating-axis row.  Its exact maximum is the maximum at the three triangle
vertices, namely
\[
 h\max\{0,c_y+|c_\zeta|/\kappa\}.
\]
After this analytic elimination, each branch is again a two-coordinate owner
LP.  The committed \(T13\) tree proves that every contained
\(p_{14}\)-owner disjoint from a \(T13\) channel contains \(p_{11}\) or
\(p_{15}\), so \(T13\) forces \(p_{14}\) lost.  The independently replayed
\(T12\) tree proves that every contained \(p_{13}\)-owner disjoint from a
\(T12\) channel contains \(p_{10}\) or \(p_{14}\), so \(T12\) forces
\(p_{13}\) lost.  Both certificates cover their full 128-branch domains at
the common target and normal replay imports no optimizer.

Every channel chord contains its unit-gap midpoint strictly.  Consequently
each top label occurs at most once, \(T12\) excludes a closed
\((12,13)\)-co-hit, and \(T13\) excludes a closed \((13,14)\)-co-hit.  The
analogous unconditional \((9,13)\) deletion is false: an exact tangential
counterexample keeps \(p_9\) interior with reserve greater than \(0.0092\).
The correct replacement is conditional.  Exact support elimination removes
both the channel triangle and the central \(L1\) centre rectangle, leaving a
ten-row system in two owner coordinates.  The outward-interval Farkas
certificate proves through the current target that, in the simultaneous
presence of an \(L1\) empty square and a \(T12\) channel, no third disjoint
square has closed set containing \(p_9,p_{13}\).

The direct channel--tube comparison proves
\[
 T13\perp R2,\qquad T12\perp L2
\]
uniformly through \(\delta=1/200\).  It keeps the exact triangular channel
variables, eliminates the two channel slacks and two tube translations
analytically, and leaves eight directed projection-overlap functions of
three scalar parameters.  An outward-interval tree with 11,437 accepted
leaves proves every one greater than \(1/50\); its smallest leaf lower bound
is \(0.0200011262672\).  Thus this package is no longer close to limiting
the deformation theorem.

The inherited channel packages are
\[
\begin{array}{c|c|c|c}
\text{channel}&\text{lost point}&\text{cohit deletions}&\text{excluded tube}\\
\hline
T12&p_{13}&(12,13)&L2\\
T13&p_{14}&(13,14)&R2.
\end{array}
\]
It also uses the certified \(L1+T12\) conditional deletion of \((9,13)\).
Past the old scalar ceiling, the outer loss clauses are weakened to
\[
 R0:(p_2\lor p_1),\qquad L2:(p_{13}\lor p_{14}),
\]
while \(L0:p_1\), \(R2:p_{14}\), the upper-middle disjunctions, and the two
closed doubleton exclusions are retained.  The resulting exact ledger has
291 failures before its three post-outer repairs.  Adding
\(L0+R0\Rightarrow p_2\) unused leaves 123; adding the inverted
\(L2+R2\Rightarrow p_{13}\) unused lemma leaves 85; adding the extra
\(T13\Rightarrow p_{13}\) loss leaves none.  Each stage checks the identical
366,084-row conservative domain, including simultaneous \(T12,T13\).

The retained upper-middle clauses
\[
 L1\Rightarrow(p_9\lor p_{12}),\qquad
 R1\Rightarrow(p_6\lor p_3)
\]
are uniform on the full deformation interval.  The exact replay pins the
owner-axis case map and combines structural and projection Bernstein charts.
The two tangent signs lost by an independent parameter enclosure are restored
by an exact monotonicity derivative, while endpoint-nonstrict charts are
closed by exact analytic identities and strict ownership.

The augmented boundary classification is also complete at the target.
The deformed 18-face triangulation keeps its 17 unit edges and six defect
edges, while every top-row chord has length at least
\(1-2\eta=0.992000469308\ldots>m_x>u\).  Hence a top-cap square can use
only the two unit gaps.  The equality audit routes axis-aligned length-one
sections to the old mesh carriers and all non-axis cap contacts, including
zero clearance, to the closed \(T12/T13\) families.  The bottom, side, and
inner-face branches are unchanged.

The remaining global packages are complete.  A uniform unit-rhombus audit
proves same- and adjacent-tube exclusion on the whole interval.  The retained
outer package certifies only \(L0:p_1\), \(R2:p_{14}\), and the two
doubletons.  A separate correlated tree proves the disjunctive \(R0/L2\)
replacement; two-tube and extra-channel trees certify the three ledger
repairs.  The carrier audit treats mesh carriers as tangent types with a free
slide parameter.  Its slide-independent inward-normal test leaves five
necessary sharing pairs, contained in the old six-pair graph, and the old
10,339-case forest enumeration remains conservative.

The theorem-level replay therefore has no residual assumption.  It checks
the package manifests, closes all 366,084 rows, and combines
\(U+R\ge E\) with \(E=U+R+1\).  Compact attainment gives the promoted bound
\[
 s(17)>L_0+\delta_*=4.447132382054341\ldots.
\]

The fixed lower-left scaffold with five new top/right channels is retired as
the primary route.  A corrected audit leaves 42 deficient rows even after
the originally proposed five channel packages; all use the middle right
channel together with the carrier path \((9,10),(10,11)\).  Repairing that
route would require an additional geometric incompatibility and still leave
three more channel families than the deformation above.

The authoritative exposition is `doc/s17_perturbed_green_scaffold.tex`; the
complete replay command is `make verify-s17-green-deformed-bound`.

## Exact Green-shaped scaffold diagnostics

The exact proof behind Green's private communication has not been recovered.
If its proposed sixteen-point set or incidence argument becomes available, a
minimal Hall-deficient family in a hypothetical seventeen-packing would have
a strong boundary-tight core:

- its point neighborhood has size one less than the square family;
- the square-point incidence graph is connected;
- every neighboring point lies on at least two square boundaries;
- every incidence is boundary-tight.

This may still provide a shorter alternate proof.  It is not needed for the
strict theorem established here: the survey's schematic instead motivated
the exact scaffold whose six failures are handled by defect charging.

The most natural exact reading of the schematic is false *as an unavoidable
set*, but it is the scaffold used in the completed defect-charge proof.
Put

\[
 t=\frac{12+2\sqrt2}{17},\qquad
 u=4t-3=\frac{8\sqrt2-3}{17},
\]

\[
 m_x=\sqrt2-\frac t2,\qquad m_y=\sqrt2-\frac12.
\]

Use rows \(y=m_y+jt\), with horizontal offsets

\[
 (0,u,u+1,u+2)\quad\text{for even }j,
 \qquad
 (0,1,2,u+2)\quad\text{for odd }j,
\]

translated by \(m_x\).  Although

\[
 t^2+u^2=1,\qquad t+2m_x=1+2m_y=2\sqrt2,
\]

the contained unit square of angle \(\pi/3\) and center

\[
 \left(\frac{7101}{5000},\frac{16347}{5000}\right)
\]

avoids all sixteen points with positive margin.  The escape belongs to an
open inter-row rhombus family, not a rounding or boundary-convention issue.

The same row combinatorics does give an exact elementary unavoidable set at

\[
 L_\triangle=2\sqrt2+\frac{13}{\sqrt{65}}
 =4.4408786744\ldots,
\]

using \(p=4/\sqrt{65}\), \(q=8/\sqrt{65}\), and
\(h=7/\sqrt{65}\).  Boundary rectangles close at equality and the interior
triangulates with edge lengths at most one because
\(h^2+p^2=1\).  This is a useful exact reconstruction of the published
lemmas, but it falls short of Green by \(0.0043297076\ldots\).  The new
programme does not try to repair the empty rhombi one point at a time.  It
uses their six tube labels to charge losses elsewhere in the packing.

## Working ideas retained as fallbacks

- A torque-balanced isolated five-square thrust arch may determine a fixed
  boundary-to-boundary segment independent of internal face shear.  If the
  generic five-route capacity statement is false, this fixed-crosscut idea
  could reduce the torque-qualified survivors to low-dimensional cap
  problems.
- The signed transverse torque identity and coherent-shear repair remain the
  best tools for charging ears and extra wall load if capacity cannot be
  proved for all physical routes.
- Tilted first-band rigidity supplies an orientation-labelled local model,
  but its current layer count is one square short of a global contradiction.

These are not part of the completed proof.  Retain them only for a larger
explicit improvement or an independent argument.

## Dead ends and warnings

| Approach | Established obstruction |
| --- | --- |
| Orientation-free unavoidable points | Computation plateaus near side \(4.37\); the supplied 17-point sheared four-column pattern is already unavoidable there.  Removing orientation cannot bridge the endpoint gap. |
| Generic placement branch-and-bound | The parallel solver stalls near \(4.416\).  More subdivision of the same relaxation is not the planned route. |
| Treating the natural Green-shaped scaffold as unavoidable | It has six robust empty-square tubes.  The retained approach is to classify and charge these defects, not to deny them. |
| Extending the old single-point \(R0/L2\) outer clauses | The governing scalar changes sign immediately above the certified rung \(712759441/500000000000\), and the old local implication has a genuine counterconfiguration at \(3/2000\).  Use the disjunctive clauses and three post-outer repairs instead. |
| Unconditional \(T12\Rightarrow\neg(9,13)\) co-hit deletion | False by an exact tangential channel/co-hit configuration.  The valid replacement is the certified closed triple exclusion conditional on an \(L1\) square also being present. |
| Scalar stress, route length, or obliquity alone | Abstract assignments satisfy all current scalar budgets.  Signed geometry or actual incidence is essential. |
| Frozen-frame force without actual torque | Alternating-frame paths can satisfy force and work while failing moment balance. |
| Ruling out every isolated five-path by equilibrium | False: genuine torque-balanced thrust arches exist above the endpoint.  They must be used as barriers or capacity obstacles. |
| Crosscut topology alone | A connected opposite-wall route separates top from bottom, but it does not automatically cap the number of squares in its complementary components. |
| Treating a local certificate as the theorem | A representative obstacle box proves only an open patch.  The outer chart cover and its exact domain bridge are indispensable. |

The former target \(s(17)>4.6\) remains a useful stress test, but it should
not control the first proof.  Exact endpoint exclusion removes a gap of more
than \(0.15\) from the immediate task and eliminates several route families
that appear only later.

## Promotion and validation rules

- **Established theorem:** numbered in the TeX archive or focused Green note,
  all hypotheses explicit, exact proof present, the relevant PDF target clean,
  and affected pages visually inspected.
- **Computational certificate:** committed input and output, outward-rounded
  verifier, deterministic replay target, and a prose bridge from exact
  geometry to every decimal interval.
- **Outer cover:** exact initial chart domain, directed interval evaluation,
  auditable subdivision manifest, and a checker which verifies that the
  child boxes cover their parent.  A list of successful sampled boxes is not
  a cover.
- **Working calculation:** explicitly labelled and kept here or in a focused
  companion note.
- **Countermodel:** retain the shortest exact witness and remove failed proof
  text from the live proof line.
- **Atlas boundary:** none of this belongs in routine atlas closure.  Only a
  separately verified source update may eventually change persisted bounds.

Useful validation commands are

~~~bash
make verify-s17-green-endpoint
make verify-s17-effective-lower-bound
make verify-s17-green-deformed-bound
make verify-s17-green-post-outer-ledger
make verify-s17-green-r0-disjunctive-loss
make verify-s17-green-l0-r0-p2-unused
make verify-s17-green-t13-p13-loss
make verify-s17-green-middle-domino
make s17-green-defect-note
make s17-effective-note
make s17-perturbed-green-note
make verify-s17-endpoint-four-chain-diagonal
make verify-s17-endpoint-shallow-v-companion
make verify-s17-diagonal-wall-elbow
make s17-kite-note
rg -n "LaTeX Warning|Undefined control|Overfull|Underfull|multiply defined" \
  build/s17_green_defect_endpoint.log
rg -n "LaTeX Warning|Undefined control|Overfull|Underfull|multiply defined" \
  build/s17_effective_lower_bound.log
rg -n "LaTeX Warning|Undefined control|Overfull|Underfull|multiply defined" \
  build/s17_perturbed_green_scaffold.log
rg -n "LaTeX Warning|Undefined control|Overfull|Underfull|multiply defined" \
  build/s17_four_center_kite_obstruction.log
~~~

The endpoint proof, the \(481/250000\) deformation theorem, and the standalone
conditional \(L2+T13\) unused-point certificate are complete.  The next local
work is to certify the two-part \(T12\) escape repair above at the concrete
target \(\delta=3/1000\), install all three correlated changes in a new finite
ledger, and replay the full theorem stack.  Only after that repair should the
same stack be pushed toward the classification ceiling near
\(0.0050480663\).  The stressed-route fallback remains unfinished and should
be resumed only for a substantially larger explicit bound or an independent
proof: it would require terminalizing every cheap labelled four- and
five-square route in the closed endpoint families, or a stronger
stress/incidence reduction that removes the surviving route boxes.
