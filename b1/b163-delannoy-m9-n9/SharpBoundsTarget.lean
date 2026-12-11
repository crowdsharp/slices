import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic

namespace SharpBounds

/-- Delannoy Lattice Path Number D(9, 9) (grid 9×9). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((∑ k ∈ Finset.range (min 9 9 + 1), Nat.choose 9 k * Nat.choose 9 k * 2 ^ k : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (1462563) := by
  unfold target_pred
  exact_mod_cast (by decide : 1462563 ≤ ∑ k ∈ Finset.range (9+1), Nat.choose 9 k * Nat.choose 9 k * 2 ^ k)
end SharpBounds

#print axioms SharpBounds.target_bound
