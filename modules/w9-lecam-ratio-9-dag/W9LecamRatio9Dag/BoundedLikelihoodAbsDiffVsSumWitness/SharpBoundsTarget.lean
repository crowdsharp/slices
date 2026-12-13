import W9LecamRatio9Dag.Specs
import Mathlib.Tactic.Linarith

open scoped Classical

namespace W9LecamRatio9Dag.BoundedLikelihoodAbsDiffVsSumWitness


theorem likelihood_abs_vs_sum_ok : W9LecamRatio9Dag.Specs.BoundedLikelihoodAbsDiffVsSumWitnessSpec := by
  intro p q hp hq hpq hqp
  rcases le_total q p with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith only [hpq]
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    linarith only [hqp]

end W9LecamRatio9Dag.BoundedLikelihoodAbsDiffVsSumWitness
