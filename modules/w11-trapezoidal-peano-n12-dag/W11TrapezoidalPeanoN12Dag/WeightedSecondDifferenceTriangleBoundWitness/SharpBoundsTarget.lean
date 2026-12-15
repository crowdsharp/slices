import W11TrapezoidalPeanoN12Dag.Specs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped Classical

namespace W11TrapezoidalPeanoN12Dag.WeightedSecondDifferenceTriangleBoundWitness


theorem second_diff_tri_ok : W11TrapezoidalPeanoN12Dag.Specs.WeightedSecondDifferenceTriangleBoundWitnessSpec := by
  intro f hdiff
  rw [abs_neg]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro j hj
  have hw : (0 : ℝ) ≤ (((j + 1) * (11 - j) : ℕ) : ℝ) / 2 :=
    div_nonneg (Nat.cast_nonneg _) zero_le_two
  rw [abs_mul, abs_of_nonneg hw]
  exact mul_le_of_le_one_right hw (hdiff j hj)

end W11TrapezoidalPeanoN12Dag.WeightedSecondDifferenceTriangleBoundWitness
