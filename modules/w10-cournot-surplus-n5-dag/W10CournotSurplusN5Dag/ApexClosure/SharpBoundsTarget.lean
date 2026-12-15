import W10CournotSurplusN5Dag.Specs
import W10CournotSurplusN5Dag.EqualOutputQuadraticMeanLowerWitness
import W10CournotSurplusN5Dag.AggregateOutputOneDimensionalEnvelopeWitness
import W10CournotSurplusN5Dag.SurplusReductionToAggregateOutputAdapter
import W10CournotSurplusN5Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ q : Fin 5 → ℝ,
    (∑ i : Fin 5, q i) - ((1 : ℝ) / 2) * (∑ i : Fin 5, q i) ^ 2 - ((1 : ℝ) / 2) * (∑ i : Fin 5, (q i) ^ 2) ≤ ((5 : ℝ) / (12 : ℝ))

example : target_conjecture = W10CournotSurplusN5Dag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
  W10CournotSurplusN5Dag.ReductionGate.reduction_gate_ok
    W10CournotSurplusN5Dag.EqualOutputQuadraticMeanLowerWitness.qm_cost_lower_ok
    W10CournotSurplusN5Dag.AggregateOutputOneDimensionalEnvelopeWitness.agg_1d_surplus_ok
    W10CournotSurplusN5Dag.SurplusReductionToAggregateOutputAdapter.surplus_to_agg_ok

end SharpBounds
