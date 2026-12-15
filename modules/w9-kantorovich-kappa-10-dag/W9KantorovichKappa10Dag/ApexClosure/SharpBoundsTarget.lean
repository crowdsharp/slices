import W9KantorovichKappa10Dag.Specs
import W9KantorovichKappa10Dag.PointwiseSecantHyperbolaUpperWitness
import W9KantorovichKappa10Dag.WeightedLinearSecantAggregationAdapter
import W9KantorovichKappa10Dag.ScaledAmGmProductFromSumUpperWitness
import W9KantorovichKappa10Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (n : ℕ) (w x : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i ∧ (1 : ℝ) ≤ x i ∧ x i ≤ (10 : ℝ)) →
    (∑ i : Fin n, w i * x i) * (∑ i : Fin n, w i / x i) ≤ ((121 : ℝ) / (40 : ℝ)) * (∑ i : Fin n, w i) ^ 2

example : target_conjecture = W9KantorovichKappa10Dag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
  W9KantorovichKappa10Dag.ReductionGate.reduction_gate_ok
    W9KantorovichKappa10Dag.PointwiseSecantHyperbolaUpperWitness.secant_hyp_upper_ok
    W9KantorovichKappa10Dag.WeightedLinearSecantAggregationAdapter.weighted_secant_sum_ok
    W9KantorovichKappa10Dag.ScaledAmGmProductFromSumUpperWitness.scaled_amgm_prod_ok

end SharpBounds
