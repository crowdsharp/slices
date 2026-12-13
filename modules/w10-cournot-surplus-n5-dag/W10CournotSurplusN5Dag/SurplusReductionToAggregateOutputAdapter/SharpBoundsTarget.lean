import W10CournotSurplusN5Dag.Specs
import Mathlib.Tactic.Linarith

namespace W10CournotSurplusN5Dag.SurplusReductionToAggregateOutputAdapter

theorem surplus_to_agg_ok : Specs.SurplusReductionToAggregateOutputAdapterSpec := by
  intro q h
  linarith only [h]

#print axioms surplus_to_agg_ok
end W10CournotSurplusN5Dag.SurplusReductionToAggregateOutputAdapter
