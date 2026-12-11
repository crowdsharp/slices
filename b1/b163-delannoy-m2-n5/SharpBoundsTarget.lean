import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic

namespace SharpBounds

/-- Delannoy Lattice Path Number D(2, 5) (grid 2×5). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((∑ k ∈ Finset.range (min 2 5 + 1), Nat.choose 2 k * Nat.choose 5 k * 2 ^ k : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (61) := by
  unfold target_pred
  exact_mod_cast (by decide : 61 ≤ ∑ k ∈ Finset.range (2+1), Nat.choose 2 k * Nat.choose 5 k * 2 ^ k)
end SharpBounds

#print axioms SharpBounds.target_bound
