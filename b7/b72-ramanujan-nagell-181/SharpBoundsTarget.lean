import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Ramanujan–Nagell largest solution `181^2 + 7 = 2^15` (`C = 15`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ x n : ℕ, x ^ 2 + 7 = 2 ^ n ∧ C ≤ (n : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (15 : ℝ) := by
  exact ⟨181, 15, by norm_num, le_rfl⟩
end SharpBounds

#print axioms SharpBounds.target_bound
