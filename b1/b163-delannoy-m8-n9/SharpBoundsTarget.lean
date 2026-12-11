import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic

namespace SharpBounds

/-- Delannoy Lattice Path Number D(8, 9) (grid 8×9). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((∑ k ∈ Finset.range (min 8 9 + 1), Nat.choose 8 k * Nat.choose 9 k * 2 ^ k : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (598417) := by
  unfold target_pred
  exact_mod_cast (by decide : 598417 ≤ ∑ k ∈ Finset.range (8+1), Nat.choose 8 k * Nat.choose 9 k * 2 ^ k)
end SharpBounds

#print axioms SharpBounds.target_bound
