import W12WardropPoaBeta1Dag.Specs
import W12WardropPoaBeta1Dag.PointwiseWardropCrossCostBoundWitness
import W12WardropPoaBeta1Dag.WardropNetworkCostAggregationAdapter
import W12WardropPoaBeta1Dag.WardropPoaRatioDivisionAdapter
import W12WardropPoaBeta1Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (n : ℕ) (a b x y : Fin n → ℝ),
    (∀ e : Fin n, 0 ≤ a e ∧ 0 ≤ b e ∧ 0 ≤ x e ∧ 0 ≤ y e ∧ b e * x e ≤ (1 : ℝ) * a e) →
    (∑ e : Fin n, (a e + b e * x e) * x e) ≤ (∑ e : Fin n, (a e + b e * x e) * y e) →
    (∑ e : Fin n, (a e + b e * x e) * x e) ≤ ((8 : ℝ) / (7 : ℝ)) * (∑ e : Fin n, (a e + b e * y e) * y e)

theorem target_theorem : target_conjecture :=
  W12WardropPoaBeta1Dag.ReductionGate.reduction_gate_ok
    W12WardropPoaBeta1Dag.PointwiseWardropCrossCostBoundWitness.wardrop_cross_cost_ok
    W12WardropPoaBeta1Dag.WardropNetworkCostAggregationAdapter.wardrop_net_agg_ok
    W12WardropPoaBeta1Dag.WardropPoaRatioDivisionAdapter.wardrop_poa_div_ok

end SharpBounds
