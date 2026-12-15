import W11DoeblinMarkovS10Dag.Specs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped Classical

namespace W11DoeblinMarkovS10Dag.MinorizedKernelColumnTriangleBoundWitness


theorem minorized_col_tri_ok : W11DoeblinMarkovS10Dag.Specs.MinorizedKernelColumnTriangleBoundWitnessSpec := by
  intro P d hfloor j
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hfloor i j))]

end W11DoeblinMarkovS10Dag.MinorizedKernelColumnTriangleBoundWitness
