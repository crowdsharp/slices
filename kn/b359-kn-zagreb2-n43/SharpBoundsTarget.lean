import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Complete Graph K_n Second Zagreb Index M₂(K_n) at n = 43 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((43 : ℝ) * (((43 : ℝ) - 1) ^ 3) / 2)

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (1592892 : ℝ) := by norm_num [target_pred]

end SharpBounds

#print axioms SharpBounds.target_bound
