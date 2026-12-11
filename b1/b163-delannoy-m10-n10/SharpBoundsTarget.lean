import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic

namespace SharpBounds

/-- Delannoy Lattice Path Number D(10, 10) (grid 10×10). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((∑ k ∈ Finset.range (min 10 10 + 1), Nat.choose 10 k * Nat.choose 10 k * 2 ^ k : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (8097453) := by
  unfold target_pred
  exact_mod_cast (by decide : 8097453 ≤ ∑ k ∈ Finset.range (10+1), Nat.choose 10 k * Nat.choose 10 k * 2 ^ k)
end SharpBounds

#print axioms SharpBounds.target_bound
