import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Dirichlet Beta β(3) Partial Sums (n = 3) -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (∑ k ∈ Finset.range 3, ((-1 : ℝ) ^ k) / (((2 * k + 1) : ℝ) ^ 3))

end SharpBounds

namespace SharpBounds
private theorem exact_sum : (∑ k ∈ Finset.range 3, ((-1 : ℝ) ^ k) / (((2 * k + 1) : ℝ) ^ 3)) = (3277/3375 : ℝ) := by
  have hi : Finset.range 3 = {0,1,2} := by decide
  rw [hi]
  norm_num

theorem target_bound : target_pred (3277/3375) := by
  unfold target_pred
  rw [exact_sum]
end SharpBounds

#print axioms SharpBounds.target_bound
