import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Möbius Ladder M_n First Zagreb Index M₁(M_n) at n = 13 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (18 * (13 : ℝ))

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (234) := by norm_num [target_pred]
end SharpBounds

#print axioms SharpBounds.target_bound
