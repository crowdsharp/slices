import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Sum

namespace SharpBounds

/-- Narayana's Cows {1, 3}-Compositions of 18 (n = 18). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((∑ b ∈ Finset.range (18 / 3 + 1), Nat.choose (18 - 2 * b) b : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (595) := by
  unfold target_pred
  exact_mod_cast (by decide : 595 ≤ ∑ b ∈ Finset.range (18 / 3 + 1), Nat.choose (18 - 2 * b) b)
end SharpBounds

#print axioms SharpBounds.target_bound
