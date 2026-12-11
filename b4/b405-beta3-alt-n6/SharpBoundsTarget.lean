import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Dirichlet Beta β(3) Partial Sums (n = 6) -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (∑ k ∈ Finset.range 6, ((-1 : ℝ) ^ k) / (((2 * k + 1) : ℝ) ^ 3))

end SharpBounds

namespace SharpBounds
private theorem exact_sum : (∑ k ∈ Finset.range 6, ((-1 : ℝ) ^ k) / (((2 * k + 1) : ℝ) ^ 3)) = (40298106682/41601569625 : ℝ) := by
  have hi : Finset.range 6 = {0,1,2,3,4,5} := by decide
  rw [hi]
  norm_num

theorem target_bound : target_pred (40298106682/41601569625) := by
  unfold target_pred
  rw [exact_sum]
end SharpBounds

#print axioms SharpBounds.target_bound
