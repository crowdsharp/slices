import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Sum

namespace SharpBounds

/-- Narayana's Cows {1, 3}-Compositions of 25 (n = 25). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((∑ b ∈ Finset.range (25 / 3 + 1), Nat.choose (25 - 2 * b) b : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (8641) := by
  unfold target_pred
  exact_mod_cast (by decide : 8641 ≤ ∑ b ∈ Finset.range (25 / 3 + 1), Nat.choose (25 - 2 * b) b)
end SharpBounds

#print axioms SharpBounds.target_bound
