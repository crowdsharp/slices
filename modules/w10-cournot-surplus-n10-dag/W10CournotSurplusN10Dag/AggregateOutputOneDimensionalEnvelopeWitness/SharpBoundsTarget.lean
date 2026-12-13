import W10CournotSurplusN10Dag.Specs
import Mathlib.Tactic.Linarith

open scoped Classical

namespace W10CournotSurplusN10Dag.AggregateOutputOneDimensionalEnvelopeWitness


theorem agg_1d_surplus_ok : W10CournotSurplusN10Dag.Specs.AggregateOutputOneDimensionalEnvelopeWitnessSpec := by
  intro Q
  nlinarith only [sq_nonneg (Q - (10 : ℝ) / 11)]

end W10CournotSurplusN10Dag.AggregateOutputOneDimensionalEnvelopeWitness
