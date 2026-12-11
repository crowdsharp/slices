import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic

namespace SharpBounds

/-- Delannoy Lattice Path Number D(4, 4) (grid 4×4). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((∑ k ∈ Finset.range (min 4 4 + 1), Nat.choose 4 k * Nat.choose 4 k * 2 ^ k : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (321) := by
  unfold target_pred
  exact_mod_cast (by decide : 321 ≤ ∑ k ∈ Finset.range (4+1), Nat.choose 4 k * Nat.choose 4 k * 2 ^ k)
end SharpBounds

#print axioms SharpBounds.target_bound
