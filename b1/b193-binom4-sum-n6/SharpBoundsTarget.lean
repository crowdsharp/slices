import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Basic.Real.Basic

namespace SharpBounds

/-- Fourth-Power Binomial Sum b_6 = ∑ C(6, k)⁴ (n = 6). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((∑ k ∈ Finset.range (6 + 1), (Nat.choose 6 k) ^ 4 : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (263844) := by
  unfold target_pred
  exact_mod_cast (by decide : 263844 ≤ (∑ k ∈ Finset.range (6+1), (Nat.choose 6 k)^4 : ℕ))
end SharpBounds

#print axioms SharpBounds.target_bound
