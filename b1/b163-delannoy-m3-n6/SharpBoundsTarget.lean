import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic

namespace SharpBounds

/-- Delannoy Lattice Path Number D(3, 6) (grid 3×6). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((∑ k ∈ Finset.range (min 3 6 + 1), Nat.choose 3 k * Nat.choose 6 k * 2 ^ k : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (377) := by
  unfold target_pred
  exact_mod_cast (by decide : 377 ≤ ∑ k ∈ Finset.range (3+1), Nat.choose 3 k * Nat.choose 6 k * 2 ^ k)
end SharpBounds

#print axioms SharpBounds.target_bound
