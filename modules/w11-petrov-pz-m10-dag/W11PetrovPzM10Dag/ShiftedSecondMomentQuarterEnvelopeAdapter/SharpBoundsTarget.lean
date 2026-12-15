import W11PetrovPzM10Dag.Specs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.Basic

namespace W11PetrovPzM10Dag.ShiftedSecondMomentQuarterEnvelopeAdapter

theorem shifted_moment_quarter_ok : W11PetrovPzM10Dag.Specs.ShiftedSecondMomentQuarterEnvelopeAdapterSpec := by
  intro n w x hmass hmean hbound
  have hexpand :
      (∑ i : Fin n, w i * (x i - ((1 : ℝ) / 2)) ^ 2) =
        ∑ i : Fin n, (w i * (x i) ^ 2 - w i * x i + ((1 : ℝ) / 4) * w i) :=
    Finset.sum_congr rfl fun _ _ => by ring1
  rw [hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hmean, hmass]
  linarith only [hbound]

#print axioms shifted_moment_quarter_ok

end W11PetrovPzM10Dag.ShiftedSecondMomentQuarterEnvelopeAdapter
