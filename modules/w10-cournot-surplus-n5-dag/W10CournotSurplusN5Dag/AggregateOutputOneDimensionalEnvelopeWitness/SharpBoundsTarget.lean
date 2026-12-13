import W10CournotSurplusN5Dag.Specs
import Mathlib.Tactic.Linarith

open scoped Classical

namespace W10CournotSurplusN5Dag.AggregateOutputOneDimensionalEnvelopeWitness


theorem agg_1d_surplus_ok : W10CournotSurplusN5Dag.Specs.AggregateOutputOneDimensionalEnvelopeWitnessSpec := by
  intro Q
  nlinarith only [sq_nonneg (Q - (5 : ℝ) / 6)]

end W10CournotSurplusN5Dag.AggregateOutputOneDimensionalEnvelopeWitness
