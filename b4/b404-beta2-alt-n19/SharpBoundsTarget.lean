import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Dirichlet Beta β(2) Partial Sums (n = 19) -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (∑ k ∈ Finset.range 19, ((-1 : ℝ) ^ k) / (((2 * k + 1) : ℝ) ^ 2))

end SharpBounds

namespace SharpBounds
private theorem exact_sum : (∑ k ∈ Finset.range 19, ((-1 : ℝ) ^ k) / (((2 * k + 1) : ℝ) ^ 2)) = (25544782843398200551543421441/27877848198120595102703900625 : ℝ) := by
  have hi : Finset.range 19 = {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18} := by decide
  rw [hi]
  norm_num

theorem target_bound : target_pred (25544782843398200551543421441/27877848198120595102703900625) := by
  unfold target_pred
  rw [exact_sum]
end SharpBounds

#print axioms SharpBounds.target_bound
