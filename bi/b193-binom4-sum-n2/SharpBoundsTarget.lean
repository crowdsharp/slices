import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Basic.Real.Basic

namespace SharpBounds

/-- Fourth-Power Binomial Sum b_2 = ∑ C(2, k)⁴ (n = 2). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((∑ k ∈ Finset.range (2 + 1), (Nat.choose 2 k) ^ 4 : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (18) := by
  unfold target_pred
  exact_mod_cast (by decide : 18 ≤ (∑ k ∈ Finset.range (2+1), (Nat.choose 2 k)^4 : ℕ))
end SharpBounds

#print axioms SharpBounds.target_bound
