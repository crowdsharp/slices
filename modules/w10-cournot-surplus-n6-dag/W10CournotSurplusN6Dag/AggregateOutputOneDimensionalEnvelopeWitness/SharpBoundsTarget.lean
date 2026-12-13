import W10CournotSurplusN6Dag.Specs
import Mathlib.Tactic.Linarith

open scoped Classical

namespace W10CournotSurplusN6Dag.AggregateOutputOneDimensionalEnvelopeWitness


theorem agg_1d_surplus_ok : W10CournotSurplusN6Dag.Specs.AggregateOutputOneDimensionalEnvelopeWitnessSpec := by
  intro Q
  nlinarith only [sq_nonneg (Q - (6 : ℝ) / 7)]

end W10CournotSurplusN6Dag.AggregateOutputOneDimensionalEnvelopeWitness
