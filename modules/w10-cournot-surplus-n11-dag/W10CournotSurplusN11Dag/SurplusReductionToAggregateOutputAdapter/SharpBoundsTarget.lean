import W10CournotSurplusN11Dag.Specs
import Mathlib.Tactic.Linarith

open scoped Classical

namespace W10CournotSurplusN11Dag.SurplusReductionToAggregateOutputAdapter


theorem surplus_to_agg_ok : W10CournotSurplusN11Dag.Specs.SurplusReductionToAggregateOutputAdapterSpec := by
  intro q hq
  linarith only [hq]

end W10CournotSurplusN11Dag.SurplusReductionToAggregateOutputAdapter
