import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Basic.Real.Basic

namespace SharpBounds

/-- Fourth-Power Binomial Sum b_9 = ∑ C(9, k)⁴ (n = 9). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((∑ k ∈ Finset.range (9 + 1), (Nat.choose 9 k) ^ 4 : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (607041380) := by
  unfold target_pred
  exact_mod_cast (by decide : 607041380 ≤ (∑ k ∈ Finset.range (9+1), (Nat.choose 9 k)^4 : ℕ))
end SharpBounds

#print axioms SharpBounds.target_bound
