import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Basic.Real.Basic

namespace SharpBounds

/-- 111-Avoiding Binary Strings of Length 15 (length n = 15). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((∑ b ∈ Finset.range (16 / 2 + 1), ∑ c ∈ Finset.range ((16 - 2 * b) / 3 + 1), Nat.choose (16 - b - 2 * c) b * Nat.choose (16 - 2 * b - 2 * c) c : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (10609) := by
  unfold target_pred
  exact_mod_cast (by decide +kernel : 10609 ≤ ∑ b ∈ Finset.range (16 / 2 + 1), ∑ c ∈ Finset.range ((16 - 2 * b) / 3 + 1), Nat.choose (16 - b - 2 * c) b * Nat.choose (16 - 2 * b - 2 * c) c)
end SharpBounds

#print axioms SharpBounds.target_bound
