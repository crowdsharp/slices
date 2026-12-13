import W10CournotSurplusN3Dag.Specs
import Mathlib.Tactic.Linarith

open scoped Classical

namespace W10CournotSurplusN3Dag.SurplusReductionToAggregateOutputAdapter


theorem surplus_to_agg_ok : W10CournotSurplusN3Dag.Specs.SurplusReductionToAggregateOutputAdapterSpec := by
  intro q hq
  linarith only [hq]

end W10CournotSurplusN3Dag.SurplusReductionToAggregateOutputAdapter
