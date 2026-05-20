import SquareFacts.RectangleScore

open Set

namespace SquareFacts

namespace RotatedSquare

abbrev Point := RectangleScore.Point

/--
The open interior of the unit square centered at `p` whose local coordinate
axes are `(c, s)` and `(-s, c)`.

The intended geometric hypotheses are `c ^ 2 + s ^ 2 = 1`; the definition is
kept total so that elementary topological facts do not need that hypothesis.
-/
def openUnitSquare (p : Point) (c s : ℝ) : Set Point :=
  {q | |(q.1 - p.1) * c + (q.2 - p.2) * s| < (1 : ℝ) / 2 ∧
    |-(q.1 - p.1) * s + (q.2 - p.2) * c| < (1 : ℝ) / 2}

lemma isOpen_openUnitSquare (p : Point) (c s : ℝ) :
    IsOpen (openUnitSquare p c s) := by
  unfold openUnitSquare
  have hx : Continuous fun q : Point => q.1 - p.1 :=
    continuous_fst.sub continuous_const
  have hy : Continuous fun q : Point => q.2 - p.2 :=
    continuous_snd.sub continuous_const
  have h₁ : Continuous fun q : Point => (q.1 - p.1) * c + (q.2 - p.2) * s :=
    (hx.mul continuous_const).add (hy.mul continuous_const)
  have h₂ : Continuous fun q : Point => -(q.1 - p.1) * s + (q.2 - p.2) * c :=
    ((hx.neg).mul continuous_const).add (hy.mul continuous_const)
  exact (isOpen_lt h₁.abs continuous_const).inter
    (isOpen_lt h₂.abs continuous_const)

lemma measurableSet_openUnitSquare (p : Point) (c s : ℝ) :
    MeasurableSet (openUnitSquare p c s) :=
  (isOpen_openUnitSquare p c s).measurableSet

lemma center_mem_openUnitSquare
    (p : Point) (c s : ℝ) :
    p ∈ openUnitSquare p c s := by
  unfold openUnitSquare
  constructor <;> simp

end RotatedSquare

end SquareFacts
