-- Adapted from albenweeks, CrowdSharp record 8156.
import W11DoeblinMarkovS5Dag.Specs
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped Classical

namespace W11DoeblinMarkovS5Dag.ZeroSumUniformBaselineShiftIdentityAdapter


theorem doeblin_shift_id_ok : W11DoeblinMarkovS5Dag.Specs.ZeroSumUniformBaselineShiftIdentityAdapterSpec := by
  intro P u v hmean j
  have hz : (∑ i : Fin 5, (u i - v i)) = 0 := by
    rw [Finset.sum_sub_distrib, hmean, sub_self]
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hz, zero_mul, sub_zero]

end W11DoeblinMarkovS5Dag.ZeroSumUniformBaselineShiftIdentityAdapter

#print axioms W11DoeblinMarkovS5Dag.ZeroSumUniformBaselineShiftIdentityAdapter.doeblin_shift_id_ok
