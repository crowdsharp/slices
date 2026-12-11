import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Sum

namespace SharpBounds

/-- Narayana's Cows {1, 3}-Compositions of 11 (n = 11). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((∑ b ∈ Finset.range (11 / 3 + 1), Nat.choose (11 - 2 * b) b : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (41) := by
  unfold target_pred
  exact_mod_cast (by decide : 41 ≤ ∑ b ∈ Finset.range (11 / 3 + 1), Nat.choose (11 - 2 * b) b)
end SharpBounds

#print axioms SharpBounds.target_bound
