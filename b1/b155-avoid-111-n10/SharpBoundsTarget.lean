import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Basic.Real.Basic

namespace SharpBounds

/-- 111-Avoiding Binary Strings of Length 10 (length n = 10). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((∑ b ∈ Finset.range (11 / 2 + 1), ∑ c ∈ Finset.range ((11 - 2 * b) / 3 + 1), Nat.choose (11 - b - 2 * c) b * Nat.choose (11 - 2 * b - 2 * c) c : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (504) := by
  unfold target_pred
  exact_mod_cast (by decide +kernel : 504 ≤ ∑ b ∈ Finset.range (11 / 2 + 1), ∑ c ∈ Finset.range ((11 - 2 * b) / 3 + 1), Nat.choose (11 - b - 2 * c) b * Nat.choose (11 - 2 * b - 2 * c) c)
end SharpBounds

#print axioms SharpBounds.target_bound
