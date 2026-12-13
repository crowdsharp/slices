import W11PetrovPzM4Dag.Specs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open scoped Classical

namespace W11PetrovPzM4Dag.ShiftedSecondMomentQuarterEnvelopeAdapter


theorem shifted_moment_quarter_ok : W11PetrovPzM4Dag.Specs.ShiftedSecondMomentQuarterEnvelopeAdapterSpec := by
  intro n w x hmass hfirst hsecond
  have hpoint (i : Fin n) :
      w i * (x i - (1 : ℝ) / 2) ^ 2 =
        w i * (x i) ^ 2 - w i * x i + ((1 : ℝ) / 4) * w i := by ring
  simp_rw [hpoint]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hfirst, hmass]
  linarith only [hsecond]

end W11PetrovPzM4Dag.ShiftedSecondMomentQuarterEnvelopeAdapter
