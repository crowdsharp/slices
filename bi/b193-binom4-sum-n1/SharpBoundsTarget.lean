import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Basic.Real.Basic

namespace SharpBounds

/-- Fourth-Power Binomial Sum b_1 = ∑ C(1, k)⁴ (n = 1). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((∑ k ∈ Finset.range (1 + 1), (Nat.choose 1 k) ^ 4 : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (2) := by
  unfold target_pred
  exact_mod_cast (by decide : 2 ≤ (∑ k ∈ Finset.range (1+1), (Nat.choose 1 k)^4 : ℕ))
end SharpBounds

#print axioms SharpBounds.target_bound
