import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Fan Graph F_n First Zagreb Index M₁(F_n) at n = 15 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((15 : ℝ) ^ 2 + 9 * (15 : ℝ) - 10)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (350) := by norm_num [target_pred]
end SharpBounds

#print axioms SharpBounds.target_bound
