import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Dirichlet Beta β(2) Partial Sums (n = 10) -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (∑ k ∈ Finset.range 10, ((-1 : ℝ) ^ k) / (((2 * k + 1) : ℝ) ^ 2))

end SharpBounds

namespace SharpBounds
private theorem exact_sum : (∑ k ∈ Finset.range 10, ((-1 : ℝ) ^ k) / (((2 * k + 1) : ℝ) ^ 2)) = (193637145687688/211688968716225 : ℝ) := by
  have hi : Finset.range 10 = {0,1,2,3,4,5,6,7,8,9} := by decide
  rw [hi]
  norm_num

theorem target_bound : target_pred (193637145687688/211688968716225) := by
  unfold target_pred
  rw [exact_sum]
end SharpBounds

#print axioms SharpBounds.target_bound
