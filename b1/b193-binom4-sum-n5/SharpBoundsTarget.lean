import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Basic.Real.Basic

namespace SharpBounds

/-- Fourth-Power Binomial Sum b_5 = ∑ C(5, k)⁴ (n = 5). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((∑ k ∈ Finset.range (5 + 1), (Nat.choose 5 k) ^ 4 : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (21252) := by
  unfold target_pred
  exact_mod_cast (by decide : 21252 ≤ (∑ k ∈ Finset.range (5+1), (Nat.choose 5 k)^4 : ℕ))
end SharpBounds

#print axioms SharpBounds.target_bound
