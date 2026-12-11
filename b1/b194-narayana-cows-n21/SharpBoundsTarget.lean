import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Sum

namespace SharpBounds

/-- Narayana's Cows {1, 3}-Compositions of 21 (n = 21). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((∑ b ∈ Finset.range (21 / 3 + 1), Nat.choose (21 - 2 * b) b : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (1873) := by
  unfold target_pred
  exact_mod_cast (by decide : 1873 ≤ ∑ b ∈ Finset.range (21 / 3 + 1), Nat.choose (21 - 2 * b) b)
end SharpBounds

#print axioms SharpBounds.target_bound
