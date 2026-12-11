import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Basic.Real.Basic

namespace SharpBounds

/-- Fourth-Power Binomial Sum b_8 = ∑ C(8, k)⁴ (n = 8). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((∑ k ∈ Finset.range (8 + 1), (Nat.choose 8 k) ^ 4 : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (44916498) := by
  unfold target_pred
  exact_mod_cast (by decide : 44916498 ≤ (∑ k ∈ Finset.range (8+1), (Nat.choose 8 k)^4 : ℕ))
end SharpBounds

#print axioms SharpBounds.target_bound
