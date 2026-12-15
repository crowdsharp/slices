import W9RoughgardenMu111Dag.Specs
import W9RoughgardenMu111Dag.PointwiseQuadraticEdgeYoungWitness
import W9RoughgardenMu111Dag.PointwiseLinearOffsetEdgeMonotoneAdapter
import W9RoughgardenMu111Dag.AffineCongestionNetworkSumAggregationWitness
import W9RoughgardenMu111Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (m : ℕ) (a b x y : Fin m → ℝ),
    (∀ e : Fin m, 0 ≤ a e ∧ 0 ≤ b e ∧ 0 ≤ x e ∧ 0 ≤ y e) →
    (∑ e : Fin m, y e * (a e * x e + b e)) ≤
      ((11 : ℝ) / (4 : ℝ)) * (∑ e : Fin m, y e * (a e * y e + b e)) + ((1 : ℝ) / (11 : ℝ)) * (∑ e : Fin m, x e * (a e * x e + b e))

example : target_conjecture = W9RoughgardenMu111Dag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
  W9RoughgardenMu111Dag.ReductionGate.reduction_gate_ok
    W9RoughgardenMu111Dag.PointwiseQuadraticEdgeYoungWitness.quad_edge_young_ok
    W9RoughgardenMu111Dag.PointwiseLinearOffsetEdgeMonotoneAdapter.lin_offset_edge_ok
    W9RoughgardenMu111Dag.AffineCongestionNetworkSumAggregationWitness.network_sum_agg_ok

end SharpBounds
