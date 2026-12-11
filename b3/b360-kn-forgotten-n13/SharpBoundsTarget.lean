import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Complete Graph K_n Forgotten Index F(K_n) at n = 13 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((13 : ℝ) * (((13 : ℝ) - 1) ^ 3))

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (22464) := by
  unfold target_pred
  norm_num
end SharpBounds

#print axioms SharpBounds.target_bound
