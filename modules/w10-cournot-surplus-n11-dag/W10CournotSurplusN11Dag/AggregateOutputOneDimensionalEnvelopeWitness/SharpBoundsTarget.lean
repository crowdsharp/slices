import W10CournotSurplusN11Dag.Specs
import Mathlib.Tactic.Linarith

namespace W10CournotSurplusN11Dag.AggregateOutputOneDimensionalEnvelopeWitness

theorem agg_1d_surplus_ok : Specs.AggregateOutputOneDimensionalEnvelopeWitnessSpec := by
  intro Q
  nlinarith [sq_nonneg (Q - (11 / 12 : ℝ))]

#print axioms agg_1d_surplus_ok
end W10CournotSurplusN11Dag.AggregateOutputOneDimensionalEnvelopeWitness
