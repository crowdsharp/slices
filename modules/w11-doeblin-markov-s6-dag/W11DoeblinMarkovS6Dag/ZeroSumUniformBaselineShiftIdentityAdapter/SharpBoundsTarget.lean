-- Adapted from albenweeks, CrowdSharp record 8156.
import W11DoeblinMarkovS6Dag.Specs
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped Classical

namespace W11DoeblinMarkovS6Dag.ZeroSumUniformBaselineShiftIdentityAdapter


theorem doeblin_shift_id_ok : W11DoeblinMarkovS6Dag.Specs.ZeroSumUniformBaselineShiftIdentityAdapterSpec := by
  intro P u v hmean j
  have hz : (∑ i : Fin 6, (u i - v i)) = 0 := by
    rw [Finset.sum_sub_distrib, hmean, sub_self]
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hz, zero_mul, sub_zero]

end W11DoeblinMarkovS6Dag.ZeroSumUniformBaselineShiftIdentityAdapter

#print axioms W11DoeblinMarkovS6Dag.ZeroSumUniformBaselineShiftIdentityAdapter.doeblin_shift_id_ok
