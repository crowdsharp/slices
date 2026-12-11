import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic

namespace SharpBounds

/-- Delannoy Lattice Path Number D(2, 4) (grid 2×4). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((∑ k ∈ Finset.range (min 2 4 + 1), Nat.choose 2 k * Nat.choose 4 k * 2 ^ k : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (41) := by
  unfold target_pred
  exact_mod_cast (by decide : 41 ≤ ∑ k ∈ Finset.range (2+1), Nat.choose 2 k * Nat.choose 4 k * 2 ^ k)
end SharpBounds

#print axioms SharpBounds.target_bound
