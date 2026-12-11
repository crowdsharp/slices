import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Basic.Real.Basic

namespace SharpBounds

/-- Fourth-Power Binomial Sum b_10 = ∑ C(10, k)⁴ (n = 10). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((∑ k ∈ Finset.range (10 + 1), (Nat.choose 10 k) ^ 4 : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (8345319268) := by
  unfold target_pred
  exact_mod_cast (by decide : 8345319268 ≤ (∑ k ∈ Finset.range (10+1), (Nat.choose 10 k)^4 : ℕ))
end SharpBounds

#print axioms SharpBounds.target_bound
