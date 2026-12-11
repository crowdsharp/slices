import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Dirichlet Beta β(2) Partial Sums (n = 2) -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (∑ k ∈ Finset.range 2, ((-1 : ℝ) ^ k) / (((2 * k + 1) : ℝ) ^ 2))

end SharpBounds

namespace SharpBounds
private theorem exact_sum : (∑ k ∈ Finset.range 2, ((-1 : ℝ) ^ k) / (((2 * k + 1) : ℝ) ^ 2)) = (8/9 : ℝ) := by
  have hi : Finset.range 2 = {0,1} := by decide
  rw [hi]
  norm_num

theorem target_bound : target_pred (8/9) := by
  unfold target_pred
  rw [exact_sum]
end SharpBounds

#print axioms SharpBounds.target_bound
