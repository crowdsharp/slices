import W10CournotSurplusN11Dag.Specs
import W10CournotSurplusN11Dag.EqualOutputQuadraticMeanLowerWitness
import W10CournotSurplusN11Dag.AggregateOutputOneDimensionalEnvelopeWitness
import W10CournotSurplusN11Dag.SurplusReductionToAggregateOutputAdapter
import W10CournotSurplusN11Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ q : Fin 11 → ℝ,
    (∑ i : Fin 11, q i) - ((1 : ℝ) / 2) * (∑ i : Fin 11, q i) ^ 2 - ((1 : ℝ) / 2) * (∑ i : Fin 11, (q i) ^ 2) ≤ ((11 : ℝ) / (24 : ℝ))

example : target_conjecture = W10CournotSurplusN11Dag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
  W10CournotSurplusN11Dag.ReductionGate.reduction_gate_ok
    W10CournotSurplusN11Dag.EqualOutputQuadraticMeanLowerWitness.qm_cost_lower_ok
    W10CournotSurplusN11Dag.AggregateOutputOneDimensionalEnvelopeWitness.agg_1d_surplus_ok
    W10CournotSurplusN11Dag.SurplusReductionToAggregateOutputAdapter.surplus_to_agg_ok

end SharpBounds
