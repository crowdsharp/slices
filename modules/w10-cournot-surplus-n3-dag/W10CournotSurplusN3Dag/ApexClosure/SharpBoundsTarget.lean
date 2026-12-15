import W10CournotSurplusN3Dag.Specs
import W10CournotSurplusN3Dag.EqualOutputQuadraticMeanLowerWitness
import W10CournotSurplusN3Dag.AggregateOutputOneDimensionalEnvelopeWitness
import W10CournotSurplusN3Dag.SurplusReductionToAggregateOutputAdapter
import W10CournotSurplusN3Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ q : Fin 3 → ℝ,
    (∑ i : Fin 3, q i) - ((1 : ℝ) / 2) * (∑ i : Fin 3, q i) ^ 2 - ((1 : ℝ) / 2) * (∑ i : Fin 3, (q i) ^ 2) ≤ ((3 : ℝ) / (8 : ℝ))

example : target_conjecture = W10CournotSurplusN3Dag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
  W10CournotSurplusN3Dag.ReductionGate.reduction_gate_ok
    W10CournotSurplusN3Dag.EqualOutputQuadraticMeanLowerWitness.qm_cost_lower_ok
    W10CournotSurplusN3Dag.AggregateOutputOneDimensionalEnvelopeWitness.agg_1d_surplus_ok
    W10CournotSurplusN3Dag.SurplusReductionToAggregateOutputAdapter.surplus_to_agg_ok

end SharpBounds
