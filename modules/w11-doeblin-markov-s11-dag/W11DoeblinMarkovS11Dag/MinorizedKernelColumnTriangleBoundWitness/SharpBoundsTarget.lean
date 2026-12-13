import W11DoeblinMarkovS11Dag.Specs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace W11DoeblinMarkovS11Dag.MinorizedKernelColumnTriangleBoundWitness

theorem minorized_col_tri_ok : W11DoeblinMarkovS11Dag.Specs.MinorizedKernelColumnTriangleBoundWitnessSpec := by
  intro P d hminor j
  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl ?_)
  intro i _
  rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hminor i j))]

#print axioms minorized_col_tri_ok

end W11DoeblinMarkovS11Dag.MinorizedKernelColumnTriangleBoundWitness
