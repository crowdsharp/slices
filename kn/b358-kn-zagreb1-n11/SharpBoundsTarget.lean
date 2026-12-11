import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Complete Graph K_n First Zagreb Index M₁(K_n) at n = 11 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((11 : ℝ) * (((11 : ℝ) - 1) ^ 2))

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (1100) := by
  unfold target_pred
  norm_num
end SharpBounds

#print axioms SharpBounds.target_bound
