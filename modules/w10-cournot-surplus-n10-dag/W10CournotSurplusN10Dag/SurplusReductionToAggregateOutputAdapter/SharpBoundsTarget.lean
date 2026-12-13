import W10CournotSurplusN10Dag.Specs
import Mathlib.Tactic.Linarith

open scoped Classical

namespace W10CournotSurplusN10Dag.SurplusReductionToAggregateOutputAdapter


theorem surplus_to_agg_ok : W10CournotSurplusN10Dag.Specs.SurplusReductionToAggregateOutputAdapterSpec := by
  intro q hq
  linarith only [hq]

end W10CournotSurplusN10Dag.SurplusReductionToAggregateOutputAdapter
