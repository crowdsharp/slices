import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Basic.Real.Basic

namespace SharpBounds

/-- Fourth-Power Binomial Sum b_7 = ∑ C(7, k)⁴ (n = 7). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((∑ k ∈ Finset.range (7 + 1), (Nat.choose 7 k) ^ 4 : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (3395016) := by
  unfold target_pred
  exact_mod_cast (by decide : 3395016 ≤ (∑ k ∈ Finset.range (7+1), (Nat.choose 7 k)^4 : ℕ))
end SharpBounds

#print axioms SharpBounds.target_bound
