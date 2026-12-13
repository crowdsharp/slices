import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Complete Graph K_n Harmonic Index H(K_n) at n = 36 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((36 : ℝ) / 2)

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (18/1 : ℝ) := by norm_num [target_pred]

end SharpBounds

#print axioms SharpBounds.target_bound
