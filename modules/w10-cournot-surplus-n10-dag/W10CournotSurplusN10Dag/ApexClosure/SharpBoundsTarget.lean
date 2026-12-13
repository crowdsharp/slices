import W10CournotSurplusN10Dag.Specs
import W10CournotSurplusN10Dag.EqualOutputQuadraticMeanLowerWitness
import W10CournotSurplusN10Dag.AggregateOutputOneDimensionalEnvelopeWitness
import W10CournotSurplusN10Dag.SurplusReductionToAggregateOutputAdapter
import W10CournotSurplusN10Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ q : Fin 10 → ℝ,
    (∑ i : Fin 10, q i) - ((1 : ℝ) / 2) * (∑ i : Fin 10, q i) ^ 2 - ((1 : ℝ) / 2) * (∑ i : Fin 10, (q i) ^ 2) ≤ ((5 : ℝ) / (11 : ℝ))

example : target_conjecture = W10CournotSurplusN10Dag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
  W10CournotSurplusN10Dag.ReductionGate.reduction_gate_ok
    W10CournotSurplusN10Dag.EqualOutputQuadraticMeanLowerWitness.qm_cost_lower_ok
    W10CournotSurplusN10Dag.AggregateOutputOneDimensionalEnvelopeWitness.agg_1d_surplus_ok
    W10CournotSurplusN10Dag.SurplusReductionToAggregateOutputAdapter.surplus_to_agg_ok

end SharpBounds
