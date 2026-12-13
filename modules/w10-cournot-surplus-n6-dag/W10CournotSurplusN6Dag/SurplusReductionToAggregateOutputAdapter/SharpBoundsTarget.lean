import W10CournotSurplusN6Dag.Specs
import Mathlib.Tactic.Linarith

open scoped Classical

namespace W10CournotSurplusN6Dag.SurplusReductionToAggregateOutputAdapter


theorem surplus_to_agg_ok : W10CournotSurplusN6Dag.Specs.SurplusReductionToAggregateOutputAdapterSpec := by
  intro q hq
  linarith only [hq]

end W10CournotSurplusN6Dag.SurplusReductionToAggregateOutputAdapter
