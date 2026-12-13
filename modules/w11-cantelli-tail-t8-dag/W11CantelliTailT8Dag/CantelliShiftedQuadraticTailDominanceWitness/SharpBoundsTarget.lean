import W11CantelliTailT8Dag.Specs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

open scoped Classical

namespace W11CantelliTailT8Dag.CantelliShiftedQuadraticTailDominanceWitness


theorem cantelli_quad_dom_ok : W11CantelliTailT8Dag.Specs.CantelliShiftedQuadraticTailDominanceWitnessSpec := by
  intro n w x hw
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_)
  · intro i hi
    have hx := (Finset.mem_filter.mp hi).2
    have hl : (65 : ℝ) ≤ (8 : ℝ) * x i + 1 := by linarith
    have hs := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 65) hl 2
    norm_num at hs
    rw [mul_comm (4225 : ℝ)]
    exact mul_le_mul_of_nonneg_left hs (hw i)
  · intro i _ _
    exact mul_nonneg (hw i) (sq_nonneg _)

end W11CantelliTailT8Dag.CantelliShiftedQuadraticTailDominanceWitness
