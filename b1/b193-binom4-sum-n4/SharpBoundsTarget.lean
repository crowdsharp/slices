import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Basic.Real.Basic

namespace SharpBounds

/-- Fourth-Power Binomial Sum b_4 = ∑ C(4, k)⁴ (n = 4). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((∑ k ∈ Finset.range (4 + 1), (Nat.choose 4 k) ^ 4 : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (1810) := by
  unfold target_pred
  exact_mod_cast (by decide : 1810 ≤ (∑ k ∈ Finset.range (4+1), (Nat.choose 4 k)^4 : ℕ))
end SharpBounds

#print axioms SharpBounds.target_bound
