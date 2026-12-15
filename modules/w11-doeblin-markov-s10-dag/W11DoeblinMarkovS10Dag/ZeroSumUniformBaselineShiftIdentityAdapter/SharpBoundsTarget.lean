import W11DoeblinMarkovS10Dag.Specs
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped Classical

namespace W11DoeblinMarkovS10Dag.ZeroSumUniformBaselineShiftIdentityAdapter


theorem doeblin_shift_id_ok : W11DoeblinMarkovS10Dag.Specs.ZeroSumUniformBaselineShiftIdentityAdapterSpec := by
  intro P u v hmean j
  have hz : (∑ i : Fin 10, (u i - v i)) = 0 := by
    rw [Finset.sum_sub_distrib, hmean, sub_self]
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hz, zero_mul, sub_zero]

end W11DoeblinMarkovS10Dag.ZeroSumUniformBaselineShiftIdentityAdapter
