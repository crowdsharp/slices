import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Open Conjecture Frontier Constant — Proved L^p Exponent Threshold for 3D Bochner–Riesz Conjecture (GHI 13/4 = 3.25, Conj. 3) (`w7-bochner-riesz-3d-p-cap`):
    Guth–Hickman–Iliopoulou (2019) proved 3D Bochner–Riesz for p > 13/4 = 3.25; the conjectured critical exponent is p = 3. -/
def target_pred (C : ℝ) : Prop := (3 : ℝ) ≤ C ∧ C ≤ 13 / 4

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (13 / 4 : ℝ) := by
  norm_num [target_pred]
end SharpBounds

#print axioms SharpBounds.target_bound
