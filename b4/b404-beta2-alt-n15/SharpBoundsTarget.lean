import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Dirichlet Beta β(2) Partial Sums (n = 15) -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (∑ k ∈ Finset.range 15, ((-1 : ℝ) ^ k) / (((2 * k + 1) : ℝ) ^ 2))

end SharpBounds

namespace SharpBounds
private theorem exact_sum : (∑ k ∈ Finset.range 15, ((-1 : ℝ) ^ k) / (((2 * k + 1) : ℝ) ^ 2)) = (19421109407275720721849/21190071060718340405625 : ℝ) := by
  have hi : Finset.range 15 = {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14} := by decide
  rw [hi]
  norm_num

theorem target_bound : target_pred (19421109407275720721849/21190071060718340405625) := by
  unfold target_pred
  rw [exact_sum]
end SharpBounds

#print axioms SharpBounds.target_bound
