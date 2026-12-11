import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Complete Graph K_n Forgotten Index F(K_n) at n = 7 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((7 : ℝ) * (((7 : ℝ) - 1) ^ 3))

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (1512) := by
  unfold target_pred
  norm_num
end SharpBounds

#print axioms SharpBounds.target_bound
