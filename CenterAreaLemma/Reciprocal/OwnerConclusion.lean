import CenterAreaLemma.Reciprocal.CyclicGeometry
import CenterAreaLemma.Reciprocal.TransitiveConclusion
import CenterAreaLemma.Reciprocal.ForceConclusion

noncomputable section

open Module
open scoped EuclideanGeometry

namespace CenterAreaLemma.Reciprocal

/-- A positive oriented determinant is the absolute determinant when the
orientation sign squares to one. -/
theorem abs_planarDet_eq_oriented
    {sigma : ℝ} {u v : Point}
    (hsigma : sigma ^ 2 = 1)
    (hpos : 0 < sigma * planarDet u v) :
    |planarDet u v| = sigma * planarDet u v := by
  rcases sq_eq_one_iff.mp hsigma with hsigma_one | hsigma_neg
  · rw [hsigma_one, one_mul] at hpos ⊢
    exact abs_of_pos hpos
  · rw [hsigma_neg, neg_one_mul] at hpos ⊢
    exact abs_of_neg (by linarith)

/-- The separating threshold is symmetric in its two endpoint frames. -/
theorem frameThreshold_swap (F G : Frame) (n : Point) :
    frameThreshold G F n = frameThreshold F G n := by
  simp only [frameThreshold]
  ring

/-- Reversing an oriented edge swaps its frames and negates its normal without
changing its separating threshold. -/
theorem frameThreshold_swap_neg (F G : Frame) (n : Point) :
    frameThreshold G F (-n) = frameThreshold F G n := by
  rw [frameThreshold_neg, frameThreshold_swap]

/-- Cyclic rotation of the reciprocal scalar system. -/
theorem SineSystem.rotate
    {l0 l1 l2 H0 H1 H2 s0 s1 s2 : ℝ}
    (h : SineSystem l0 l1 l2 H0 H1 H2 s0 s1 s2) :
    SineSystem l1 l2 l0 H1 H2 H0 s1 s2 s0 := by
  rcases h with ⟨h0, h1, h2⟩
  exact ⟨h1, h2, h0⟩

/-- Reversal of the vertex order in the reciprocal scalar system. -/
theorem SineSystem.reverse
    {l0 l1 l2 H0 H1 H2 s0 s1 s2 : ℝ}
    (h : SineSystem l0 l1 l2 H0 H1 H2 s0 s1 s2) :
    SineSystem l2 l1 l0 H2 H1 H0 s1 s0 s2 := by
  rcases h with ⟨h0, h1, h2⟩
  exact ⟨by simpa [add_comm] using h2,
    by simpa [add_comm] using h1,
    by simpa [add_comm] using h0⟩

private theorem oriented_planarDet_reverse (sigma : ℝ) (u v : Point) :
    (-sigma) * planarDet (-v) (-u) = sigma * planarDet u v := by
  rw [planarDet_neg_left, planarDet_neg_right, planarDet_swap]
  ring

/-- The cyclic normal theorem, packaged in the frame-owned form used by the
owner enumeration. -/
private theorem weighted_sum_ge_two_of_cyclic_owner_system
    {F0 F1 F2 : Frame} {n0 n1 n2 : Point}
    {sigma l0 l1 l2 H0 H1 H2 : ℝ}
    (hn0 : F0.IsAxis n0)
    (hn1 : F1.IsAxis n1)
    (hn2 : F2.IsAxis n2)
    (hsigma : sigma ^ 2 = 1)
    (hs0 : 0 < sigma * planarDet n0 n1)
    (hs1 : 0 < sigma * planarDet n1 n2)
    (hs2 : 0 < sigma * planarDet n2 n0)
    (hl0 : 0 ≤ l0) (hl1 : 0 ≤ l1) (hl2 : 0 ≤ l2)
    (hsystem : SineSystem l0 l1 l2 H0 H1 H2
      (sigma * planarDet n0 n1)
      (sigma * planarDet n1 n2)
      (sigma * planarDet n2 n0))
    (hH0 : H0 = frameThreshold F0 F1 n0)
    (hH1 : H1 = frameThreshold F1 F2 n1)
    (hH2 : H2 = frameThreshold F2 F0 n2) :
    2 ≤ H0 * l0 + H1 * l1 + H2 * l2 := by
  have hthreshold0 :
      H0 = (1 + |inner ℝ n0 n1| + sigma * planarDet n0 n1) / 2 := by
    rw [hH0, frameThreshold_eq_of_left_axis hn0 hn1,
      abs_planarDet_eq_oriented hsigma hs0]
  have hthreshold1 :
      H1 = (1 + |inner ℝ n1 n2| + sigma * planarDet n1 n2) / 2 := by
    rw [hH1, frameThreshold_eq_of_left_axis hn1 hn2,
      abs_planarDet_eq_oriented hsigma hs1]
  have hthreshold2 :
      H2 = (1 + |inner ℝ n2 n0| + sigma * planarDet n2 n0) / 2 := by
    rw [hH2, frameThreshold_eq_of_left_axis hn2 hn0,
      abs_planarDet_eq_oriented hsigma hs2]
  have hlambda_sum := lambda_sum_ge_two_of_cyclic_normal_system
    hn0.norm_eq_one hn1.norm_eq_one hn2.norm_eq_one hsigma
    hs0 hs1 hs2 hsystem hthreshold0 hthreshold1 hthreshold2
  have hweighted := weighted_contact_sum_ge_two
    l0 l1 l2 H0 H1 H2 hl0 hl1 hl2
    (by rw [hH0]; exact one_le_frameThreshold F0 F1 n0 hn0.norm_eq_one)
    (by rw [hH1]; exact one_le_frameThreshold F1 F2 n1 hn1.norm_eq_one)
    (by rw [hH2]; exact one_le_frameThreshold F2 F0 n2 hn2.norm_eq_one)
    hlambda_sum
  nlinarith

/-- Every positive-winding assignment of three owned square-frame branches
forces the weighted reciprocal contact sum to be at least two. -/
theorem weighted_sum_ge_two_of_owned_branches
    (A B C : Frame)
    (b0 : OwnedBranch A B) (b1 : OwnedBranch B C) (b2 : OwnedBranch C A)
    {sigma l0 l1 l2 : ℝ}
    (hsigma : sigma ^ 2 = 1)
    (hs0 : 0 < sigma * planarDet b0.normal b1.normal)
    (hs1 : 0 < sigma * planarDet b1.normal b2.normal)
    (hs2 : 0 < sigma * planarDet b2.normal b0.normal)
    (hl0 : 0 ≤ l0) (hl1 : 0 ≤ l1) (hl2 : 0 ≤ l2)
    (hsystem : SineSystem l0 l1 l2
      (frameThreshold A B b0.normal)
      (frameThreshold B C b1.normal)
      (frameThreshold C A b2.normal)
      (sigma * planarDet b0.normal b1.normal)
      (sigma * planarDet b1.normal b2.normal)
      (sigma * planarDet b2.normal b0.normal)) :
    2 ≤ frameThreshold A B b0.normal * l0 +
      frameThreshold B C b1.normal * l1 +
        frameThreshold C A b2.normal * l2 := by
  cases howner0 : b0.owner <;>
    cases howner1 : b1.owner <;>
      cases howner2 : b2.owner
  · -- LLL: cyclic owner order A, B, C.
    have hn0 : A.IsAxis b0.normal := by
      simpa [howner0] using b0.normal_owner
    have hn1 : B.IsAxis b1.normal := by
      simpa [howner1] using b1.normal_owner
    have hn2 : C.IsAxis b2.normal := by
      simpa [howner2] using b2.normal_owner
    exact weighted_sum_ge_two_of_cyclic_owner_system
      hn0 hn1 hn2 hsigma hs0 hs1 hs2 hl0 hl1 hl2 hsystem rfl rfl rfl
  · -- LLR: transitive order A > B > C.
    have hn0 : A.IsAxis b0.normal := by
      simpa [howner0] using b0.normal_owner
    have hn1 : B.IsAxis b1.normal := by
      simpa [howner1] using b1.normal_owner
    have hn2 : A.IsAxis b2.normal := by
      simpa [howner2] using b2.normal_owner
    exact weighted_sum_ge_two_of_transitive_owner_system
      hn0 hn1 hn2 hsigma hs0 hs1 hs2 hl0 hl1 hl2 hsystem rfl rfl rfl
  · -- LRL: transitive order C > A > B (two cyclic rotations).
    have hn0 : A.IsAxis b0.normal := by
      simpa [howner0] using b0.normal_owner
    have hn1 : C.IsAxis b1.normal := by
      simpa [howner1] using b1.normal_owner
    have hn2 : C.IsAxis b2.normal := by
      simpa [howner2] using b2.normal_owner
    have h := weighted_sum_ge_two_of_transitive_owner_system
      hn2 hn0 hn1 hsigma hs2 hs0 hs1 hl2 hl0 hl1
      hsystem.rotate.rotate rfl rfl rfl
    nlinarith
  · -- LRR: transitive order A > C > B (reversal).
    have hn0 : A.IsAxis b0.normal := by
      simpa [howner0] using b0.normal_owner
    have hn1 : C.IsAxis b1.normal := by
      simpa [howner1] using b1.normal_owner
    have hn2 : A.IsAxis b2.normal := by
      simpa [howner2] using b2.normal_owner
    have hsigma' : (-sigma) ^ 2 = 1 := by nlinarith
    have hs0' : 0 < (-sigma) * planarDet (-b2.normal) (-b1.normal) := by
      rw [oriented_planarDet_reverse]
      exact hs1
    have hs1' : 0 < (-sigma) * planarDet (-b1.normal) (-b0.normal) := by
      rw [oriented_planarDet_reverse]
      exact hs0
    have hs2' : 0 < (-sigma) * planarDet (-b0.normal) (-b2.normal) := by
      rw [oriented_planarDet_reverse]
      exact hs2
    have hsystem' : SineSystem l2 l1 l0
        (frameThreshold C A b2.normal)
        (frameThreshold B C b1.normal)
        (frameThreshold A B b0.normal)
        ((-sigma) * planarDet (-b2.normal) (-b1.normal))
        ((-sigma) * planarDet (-b1.normal) (-b0.normal))
        ((-sigma) * planarDet (-b0.normal) (-b2.normal)) := by
      simpa only [oriented_planarDet_reverse] using hsystem.reverse
    have h := weighted_sum_ge_two_of_transitive_owner_system
      hn2.neg hn1.neg hn0.neg hsigma' hs0' hs1' hs2'
      hl2 hl1 hl0 hsystem'
      (frameThreshold_swap_neg C A b2.normal).symm
      (frameThreshold_swap_neg B C b1.normal).symm
      (frameThreshold_swap_neg A B b0.normal).symm
    nlinarith
  · -- RLL: transitive order B > C > A (one cyclic rotation).
    have hn0 : B.IsAxis b0.normal := by
      simpa [howner0] using b0.normal_owner
    have hn1 : B.IsAxis b1.normal := by
      simpa [howner1] using b1.normal_owner
    have hn2 : C.IsAxis b2.normal := by
      simpa [howner2] using b2.normal_owner
    have h := weighted_sum_ge_two_of_transitive_owner_system
      hn1 hn2 hn0 hsigma hs1 hs2 hs0 hl1 hl2 hl0
      hsystem.rotate rfl rfl rfl
    nlinarith
  · -- RLR: transitive order B > A > C (reversal, then two rotations).
    have hn0 : B.IsAxis b0.normal := by
      simpa [howner0] using b0.normal_owner
    have hn1 : B.IsAxis b1.normal := by
      simpa [howner1] using b1.normal_owner
    have hn2 : A.IsAxis b2.normal := by
      simpa [howner2] using b2.normal_owner
    have hsigma' : (-sigma) ^ 2 = 1 := by nlinarith
    have hs0' : 0 < (-sigma) * planarDet (-b0.normal) (-b2.normal) := by
      rw [oriented_planarDet_reverse]
      exact hs2
    have hs1' : 0 < (-sigma) * planarDet (-b2.normal) (-b1.normal) := by
      rw [oriented_planarDet_reverse]
      exact hs1
    have hs2' : 0 < (-sigma) * planarDet (-b1.normal) (-b0.normal) := by
      rw [oriented_planarDet_reverse]
      exact hs0
    have hsystem' : SineSystem l0 l2 l1
        (frameThreshold A B b0.normal)
        (frameThreshold C A b2.normal)
        (frameThreshold B C b1.normal)
        ((-sigma) * planarDet (-b0.normal) (-b2.normal))
        ((-sigma) * planarDet (-b2.normal) (-b1.normal))
        ((-sigma) * planarDet (-b1.normal) (-b0.normal)) := by
      simpa only [oriented_planarDet_reverse] using hsystem.reverse.rotate.rotate
    have h := weighted_sum_ge_two_of_transitive_owner_system
      hn0.neg hn2.neg hn1.neg hsigma' hs0' hs1' hs2'
      hl0 hl2 hl1 hsystem'
      (frameThreshold_swap_neg A B b0.normal).symm
      (frameThreshold_swap_neg C A b2.normal).symm
      (frameThreshold_swap_neg B C b1.normal).symm
    nlinarith
  · -- RRL: transitive order C > B > A (reversal, then one rotation).
    have hn0 : B.IsAxis b0.normal := by
      simpa [howner0] using b0.normal_owner
    have hn1 : C.IsAxis b1.normal := by
      simpa [howner1] using b1.normal_owner
    have hn2 : C.IsAxis b2.normal := by
      simpa [howner2] using b2.normal_owner
    have hsigma' : (-sigma) ^ 2 = 1 := by nlinarith
    have hs0' : 0 < (-sigma) * planarDet (-b1.normal) (-b0.normal) := by
      rw [oriented_planarDet_reverse]
      exact hs0
    have hs1' : 0 < (-sigma) * planarDet (-b0.normal) (-b2.normal) := by
      rw [oriented_planarDet_reverse]
      exact hs2
    have hs2' : 0 < (-sigma) * planarDet (-b2.normal) (-b1.normal) := by
      rw [oriented_planarDet_reverse]
      exact hs1
    have hsystem' : SineSystem l1 l0 l2
        (frameThreshold B C b1.normal)
        (frameThreshold A B b0.normal)
        (frameThreshold C A b2.normal)
        ((-sigma) * planarDet (-b1.normal) (-b0.normal))
        ((-sigma) * planarDet (-b0.normal) (-b2.normal))
        ((-sigma) * planarDet (-b2.normal) (-b1.normal)) := by
      simpa only [oriented_planarDet_reverse] using hsystem.reverse.rotate
    have h := weighted_sum_ge_two_of_transitive_owner_system
      hn1.neg hn0.neg hn2.neg hsigma' hs0' hs1' hs2'
      hl1 hl0 hl2 hsystem'
      (frameThreshold_swap_neg B C b1.normal).symm
      (frameThreshold_swap_neg A B b0.normal).symm
      (frameThreshold_swap_neg C A b2.normal).symm
    nlinarith
  · -- RRR: cyclic owner order after reversing to A, C, B.
    have hn0 : B.IsAxis b0.normal := by
      simpa [howner0] using b0.normal_owner
    have hn1 : C.IsAxis b1.normal := by
      simpa [howner1] using b1.normal_owner
    have hn2 : A.IsAxis b2.normal := by
      simpa [howner2] using b2.normal_owner
    have hsigma' : (-sigma) ^ 2 = 1 := by nlinarith
    have hs0' : 0 < (-sigma) * planarDet (-b2.normal) (-b1.normal) := by
      rw [oriented_planarDet_reverse]
      exact hs1
    have hs1' : 0 < (-sigma) * planarDet (-b1.normal) (-b0.normal) := by
      rw [oriented_planarDet_reverse]
      exact hs0
    have hs2' : 0 < (-sigma) * planarDet (-b0.normal) (-b2.normal) := by
      rw [oriented_planarDet_reverse]
      exact hs2
    have hsystem' : SineSystem l2 l1 l0
        (frameThreshold C A b2.normal)
        (frameThreshold B C b1.normal)
        (frameThreshold A B b0.normal)
        ((-sigma) * planarDet (-b2.normal) (-b1.normal))
        ((-sigma) * planarDet (-b1.normal) (-b0.normal))
        ((-sigma) * planarDet (-b0.normal) (-b2.normal)) := by
      simpa only [oriented_planarDet_reverse] using hsystem.reverse
    have h := weighted_sum_ge_two_of_cyclic_owner_system
      hn2.neg hn1.neg hn0.neg hsigma' hs0' hs1' hs2'
      hl2 hl1 hl0 hsystem'
      (frameThreshold_swap_neg C A b2.normal).symm
      (frameThreshold_swap_neg B C b1.normal).symm
      (frameThreshold_swap_neg A B b0.normal).symm
    nlinarith

end CenterAreaLemma.Reciprocal
