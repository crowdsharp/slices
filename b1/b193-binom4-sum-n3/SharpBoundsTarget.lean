import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Basic.Real.Basic

namespace SharpBounds

/-- Fourth-Power Binomial Sum b_3 = ∑ C(3, k)⁴ (n = 3). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((∑ k ∈ Finset.range (3 + 1), (Nat.choose 3 k) ^ 4 : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (164) := by
  unfold target_pred
  exact_mod_cast (by decide : 164 ≤ (∑ k ∈ Finset.range (3+1), (Nat.choose 3 k)^4 : ℕ))
end SharpBounds

#print axioms SharpBounds.target_bound
