import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Catalan–Mihăilescu consecutive perfect powers witness `3^2 - 2^3 = 1` (`C = 0`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ x y a b : ℕ, 2 ≤ a ∧ 2 ≤ b ∧ 2 ≤ x ∧ 2 ≤ y ∧ |((x ^ a : ℕ) : ℝ) - ((y ^ b : ℕ) : ℝ) - 1| ≤ C

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (0 : ℝ) := by
  exact ⟨3, 2, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
end SharpBounds

#print axioms SharpBounds.target_bound
