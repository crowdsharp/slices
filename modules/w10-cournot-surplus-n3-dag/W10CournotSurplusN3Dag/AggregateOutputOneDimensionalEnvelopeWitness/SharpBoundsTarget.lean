import W10CournotSurplusN3Dag.Specs
import Mathlib.Tactic.Linarith

open scoped Classical

namespace W10CournotSurplusN3Dag.AggregateOutputOneDimensionalEnvelopeWitness


theorem agg_1d_surplus_ok : W10CournotSurplusN3Dag.Specs.AggregateOutputOneDimensionalEnvelopeWitnessSpec := by
  intro Q
  nlinarith only [sq_nonneg (Q - (3 : ℝ) / 4)]

end W10CournotSurplusN3Dag.AggregateOutputOneDimensionalEnvelopeWitness
