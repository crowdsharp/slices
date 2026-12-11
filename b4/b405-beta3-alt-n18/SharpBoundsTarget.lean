import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Dirichlet Beta β(3) Partial Sums (n = 18) -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (∑ k ∈ Finset.range 18, ((-1 : ℝ) ^ k) / (((2 * k + 1) : ℝ) ^ 3))

end SharpBounds

namespace SharpBounds
private theorem exact_sum : (∑ k ∈ Finset.range 18, ((-1 : ℝ) ^ k) / (((2 * k + 1) : ℝ) ^ 3)) = (89038648551400605996759578468209855238/91893268965418617764445120486697078125 : ℝ) := by
  have hi : Finset.range 18 = {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17} := by decide
  rw [hi]
  norm_num

theorem target_bound : target_pred (89038648551400605996759578468209855238/91893268965418617764445120486697078125) := by
  unfold target_pred
  rw [exact_sum]
end SharpBounds

#print axioms SharpBounds.target_bound
