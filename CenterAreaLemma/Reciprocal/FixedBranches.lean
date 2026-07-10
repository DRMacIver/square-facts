import CenterAreaLemma.Reciprocal.Frames

noncomputable section

open Set Module
open scoped EuclideanGeometry

namespace CenterAreaLemma.Reciprocal

/-- Which endpoint frame supplies the selected separating axis. -/
inductive BranchOwner
  | left
  | right
  deriving DecidableEq

/-- One selected finite separating-axis branch for a pair of framed squares.
The normal is oriented from the left center toward the right center. -/
structure OwnedBranch (F G : Frame) where
  owner : BranchOwner
  normal : Point
  normal_norm : ‖normal‖ = (1 : ℝ)
  normal_owner :
    match owner with
    | .left => F.IsAxis normal
    | .right => G.IsAxis normal

/-- The fixed affine inequality associated with a selected branch. -/
def OwnedBranch.Holds {F G : Frame} (b : OwnedBranch F G)
    (P Q : Point) : Prop :=
  frameThreshold F G b.normal ≤ inner ℝ (Q - P) b.normal

theorem OwnedBranch.threshold_ge_one {F G : Frame} (b : OwnedBranch F G) :
    1 ≤ frameThreshold F G b.normal :=
  one_le_frameThreshold F G b.normal b.normal_norm

private theorem exists_ownedBranch_of_axis
    {F G : Frame} {P Q n : Point} (owner : BranchOwner)
    (hnorm : ‖n‖ = (1 : ℝ))
    (howner : match owner with
      | .left => F.IsAxis n
      | .right => G.IsAxis n)
    (hsep : frameThreshold F G n ≤ |inner ℝ (Q - P) n|) :
    ∃ b : OwnedBranch F G, b.Holds P Q := by
  by_cases hproj : 0 ≤ inner ℝ (Q - P) n
  · let b : OwnedBranch F G :=
      { owner := owner
        normal := n
        normal_norm := hnorm
        normal_owner := howner }
    refine ⟨b, ?_⟩
    simpa [OwnedBranch.Holds, b, abs_of_nonneg hproj] using hsep
  · have hproj_nonpos : inner ℝ (Q - P) n ≤ 0 := le_of_not_ge hproj
    let b : OwnedBranch F G :=
      { owner := owner
        normal := -n
        normal_norm := by simpa using hnorm
        normal_owner := by
          cases owner with
          | left => exact Frame.IsAxis.neg howner
          | right => exact Frame.IsAxis.neg howner }
    refine ⟨b, ?_⟩
    rw [OwnedBranch.Holds, frameThreshold_neg]
    simpa [b, inner_neg_right, abs_of_nonpos hproj_nonpos] using hsep

/-- The existing finite separating-axis theorem, repackaged as one oriented
owned branch. This module imports `Geometry`, not `Basic`, so the extraction is
independent of the existing center-area theorem. -/
theorem exists_ownedBranch_of_disjoint
    (S T : UnitSquare) (F G : Frame)
    (hframeS : S.carrier = F.carrierAt S.center)
    (hframeT : T.carrier = G.carrierAt T.center)
    (hdisj : Disjoint (interior S.carrier) (interior T.carrier)) :
    ∃ b : OwnedBranch F G, b.Holds S.center T.center := by
  have hsat := unit_square_disjoint_separating_axis
    S T F.e F.f G.e G.f
    F.e_norm F.f_norm F.orthogonal hframeS
    G.e_norm G.f_norm G.orthogonal hframeT hdisj
  rcases hsat with hGe | hGf | hFe | hFf
  · apply exists_ownedBranch_of_axis (F := F) (G := G)
      (P := S.center) (Q := T.center) .right G.e_norm G.isAxis_e
    rw [frameThreshold, Frame.halfWidth_axis G.isAxis_e]
    simpa [Frame.halfWidth] using hGe
  · apply exists_ownedBranch_of_axis (F := F) (G := G)
      (P := S.center) (Q := T.center) .right G.f_norm G.isAxis_f
    rw [frameThreshold, Frame.halfWidth_axis G.isAxis_f]
    simpa [Frame.halfWidth, real_inner_comm] using hGf
  · apply exists_ownedBranch_of_axis (F := F) (G := G)
      (P := S.center) (Q := T.center) .left F.e_norm F.isAxis_e
    rw [frameThreshold, Frame.halfWidth_axis F.isAxis_e]
    simpa [Frame.halfWidth, real_inner_comm] using hFe
  · apply exists_ownedBranch_of_axis (F := F) (G := G)
      (P := S.center) (Q := T.center) .left F.f_norm F.isAxis_f
    rw [frameThreshold, Frame.halfWidth_axis F.isAxis_f]
    simpa [Frame.halfWidth, real_inner_comm] using hFf

/-- A held branch alone forces unit center separation. This is the only
geometric consequence needed to compactify the later fixed-branch center
minimization. -/
theorem dist_ge_one_of_ownedBranch_holds
    {F G : Frame} (b : OwnedBranch F G) {P Q : Point}
    (hholds : b.Holds P Q) :
    1 ≤ dist P Q := by
  have hthreshold : 1 ≤ frameThreshold F G b.normal := b.threshold_ge_one
  have hinner_le :
      inner ℝ (Q - P) b.normal ≤ ‖Q - P‖ * ‖b.normal‖ :=
    real_inner_le_norm (Q - P) b.normal
  have hnorm : 1 ≤ ‖Q - P‖ := by
    rw [b.normal_norm, mul_one] at hinner_le
    exact le_trans hthreshold (le_trans hholds hinner_le)
  simpa [dist_eq_norm, norm_sub_rev] using hnorm

end CenterAreaLemma.Reciprocal
