import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Basic.Real.Basic

namespace SharpBounds

/-- 111-Avoiding Binary Strings of Length 8 (length n = 8). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((∑ b ∈ Finset.range (9 / 2 + 1), ∑ c ∈ Finset.range ((9 - 2 * b) / 3 + 1), Nat.choose (9 - b - 2 * c) b * Nat.choose (9 - 2 * b - 2 * c) c : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (149) := by
  unfold target_pred
  exact_mod_cast (by decide +kernel : 149 ≤ ∑ b ∈ Finset.range (9 / 2 + 1), ∑ c ∈ Finset.range ((9 - 2 * b) / 3 + 1), Nat.choose (9 - b - 2 * c) b * Nat.choose (9 - 2 * b - 2 * c) c)
end SharpBounds

#print axioms SharpBounds.target_bound
