/- CrowdSharp Constructive Sub-DAG Sink Module: `W9RoughgardenMu19Dag.ApexClosure`
   Role: Top-level .olean assembly sink importing W9RoughgardenMu19Dag building blocks to close summit-w9-roughgarden-affine-smoothness-mu-1-9
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry, 0 native_decide)
   Required Export: `theorem target_theorem : target_conjecture` inside `namespace SharpBounds` -/

import W9RoughgardenMu19Dag.Specs
import W9RoughgardenMu19Dag.PointwiseQuadraticEdgeYoungWitness
import W9RoughgardenMu19Dag.PointwiseLinearOffsetEdgeMonotoneAdapter
import W9RoughgardenMu19Dag.AffineCongestionNetworkSumAggregationWitness
import W9RoughgardenMu19Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (m : ℕ) (a b x y : Fin m → ℝ),
    (∀ e : Fin m, 0 ≤ a e ∧ 0 ≤ b e ∧ 0 ≤ x e ∧ 0 ≤ y e) →
    (∑ e : Fin m, y e * (a e * x e + b e)) ≤
      ((9 : ℝ) / (4 : ℝ)) * (∑ e : Fin m, y e * (a e * y e + b e)) + ((1 : ℝ) / (9 : ℝ)) * (∑ e : Fin m, x e * (a e * x e + b e))

-- Prove `theorem target_theorem : target_conjecture := ...` by combining the verified upstream `W9RoughgardenMu19Dag.*` modules:
theorem target_theorem : target_conjecture :=
  W9RoughgardenMu19Dag.ReductionGate.reduction_gate_ok
    W9RoughgardenMu19Dag.PointwiseQuadraticEdgeYoungWitness.quad_edge_young_ok
    W9RoughgardenMu19Dag.PointwiseLinearOffsetEdgeMonotoneAdapter.lin_offset_edge_ok
    W9RoughgardenMu19Dag.AffineCongestionNetworkSumAggregationWitness.network_sum_agg_ok

#print axioms target_theorem

end SharpBounds
