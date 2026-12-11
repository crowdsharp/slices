import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic

namespace SharpBounds

/-- Delannoy Lattice Path Number D(5, 8) (grid 5×8). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((∑ k ∈ Finset.range (min 5 8 + 1), Nat.choose 5 k * Nat.choose 8 k * 2 ^ k : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (13073) := by
  unfold target_pred
  exact_mod_cast (by decide : 13073 ≤ ∑ k ∈ Finset.range (5+1), Nat.choose 5 k * Nat.choose 8 k * 2 ^ k)
end SharpBounds

#print axioms SharpBounds.target_bound
