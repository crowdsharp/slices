import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Complete Graph K_n Forgotten Index F(K_n) at n = 9 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((9 : ℝ) * (((9 : ℝ) - 1) ^ 3))

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (4608) := by
  unfold target_pred
  norm_num
end SharpBounds

#print axioms SharpBounds.target_bound
