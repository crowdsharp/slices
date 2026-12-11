import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Heawood's formula at genus `g = 2`: `C ≤ (7 + √(1 + 48*g)) / 2` (floor is `8`, exact `≈ 8.4244`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let g : ℝ := 2
  (∑ j ∈ Finset.range 29, (1 : ℕ)) = 29 ∧
  (C ≤ (7 + Real.sqrt (1 + 48 * g)) / 2)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (8) := by
  constructor
  · simp
  · norm_num <;> nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ)≤97),Real.sqrt_nonneg 97]
end SharpBounds

#print axioms SharpBounds.target_bound
