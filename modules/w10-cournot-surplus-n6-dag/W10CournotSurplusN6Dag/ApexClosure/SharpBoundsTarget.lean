import W10CournotSurplusN6Dag.Specs
import W10CournotSurplusN6Dag.EqualOutputQuadraticMeanLowerWitness
import W10CournotSurplusN6Dag.AggregateOutputOneDimensionalEnvelopeWitness
import W10CournotSurplusN6Dag.SurplusReductionToAggregateOutputAdapter
import W10CournotSurplusN6Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ q : Fin 6 → ℝ,
    (∑ i : Fin 6, q i) - ((1 : ℝ) / 2) * (∑ i : Fin 6, q i) ^ 2 - ((1 : ℝ) / 2) * (∑ i : Fin 6, (q i) ^ 2) ≤ ((3 : ℝ) / (7 : ℝ))

example : target_conjecture = W10CournotSurplusN6Dag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
  W10CournotSurplusN6Dag.ReductionGate.reduction_gate_ok
    W10CournotSurplusN6Dag.EqualOutputQuadraticMeanLowerWitness.qm_cost_lower_ok
    W10CournotSurplusN6Dag.AggregateOutputOneDimensionalEnvelopeWitness.agg_1d_surplus_ok
    W10CournotSurplusN6Dag.SurplusReductionToAggregateOutputAdapter.surplus_to_agg_ok

end SharpBounds
