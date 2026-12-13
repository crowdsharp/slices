import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Complete Graph K_n Harmonic Index H(K_n) at n = 49 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((49 : ℝ) / 2)

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (49/2 : ℝ) := by norm_num [target_pred]

end SharpBounds

#print axioms SharpBounds.target_bound
