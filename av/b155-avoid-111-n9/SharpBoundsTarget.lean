import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Basic.Real.Basic

namespace SharpBounds

/-- 111-Avoiding Binary Strings of Length 9 (length n = 9). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((∑ b ∈ Finset.range (10 / 2 + 1), ∑ c ∈ Finset.range ((10 - 2 * b) / 3 + 1), Nat.choose (10 - b - 2 * c) b * Nat.choose (10 - 2 * b - 2 * c) c : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (274) := by
  unfold target_pred
  exact_mod_cast (by decide +kernel : 274 ≤ ∑ b ∈ Finset.range (10 / 2 + 1), ∑ c ∈ Finset.range ((10 - 2 * b) / 3 + 1), Nat.choose (10 - b - 2 * c) b * Nat.choose (10 - 2 * b - 2 * c) c)
end SharpBounds

#print axioms SharpBounds.target_bound
