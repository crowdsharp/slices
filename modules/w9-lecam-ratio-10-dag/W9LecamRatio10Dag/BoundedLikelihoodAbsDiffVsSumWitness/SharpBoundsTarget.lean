import W9LecamRatio10Dag.Specs
import Mathlib.Tactic.Linarith

namespace W9LecamRatio10Dag.BoundedLikelihoodAbsDiffVsSumWitness

theorem likelihood_abs_vs_sum_ok : Specs.BoundedLikelihoodAbsDiffVsSumWitnessSpec := by
  intro p q _ _ hpq hqp
  rcases le_total q p with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith only [hpq]
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    linarith only [hqp]

#print axioms likelihood_abs_vs_sum_ok
end W9LecamRatio10Dag.BoundedLikelihoodAbsDiffVsSumWitness
