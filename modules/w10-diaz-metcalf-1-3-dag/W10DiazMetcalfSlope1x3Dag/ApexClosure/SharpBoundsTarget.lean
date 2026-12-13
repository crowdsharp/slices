/- CrowdSharp Constructive Sub-DAG Sink Module: `W10DiazMetcalfSlope1x3Dag.ApexClosure`
   Role: Top-level .olean assembly sink importing W10DiazMetcalfSlope1x3Dag building blocks to close summit-w10-diaz-metcalf-complementary-slope-1-3
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry, 0 native_decide)
   Required Export: `theorem target_theorem : target_conjecture` inside `namespace SharpBounds` -/

import W10DiazMetcalfSlope1x3Dag.Specs
import W10DiazMetcalfSlope1x3Dag.PointwiseConeFactorizationWitness
import W10DiazMetcalfSlope1x3Dag.SumQuadraticSplitIdentityAdapter
import W10DiazMetcalfSlope1x3Dag.PointwiseToGlobalDiazMetcalfSumAdapter
import W10DiazMetcalfSlope1x3Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (n : ℕ) (u v : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ u i ∧ u i ≤ v i ∧ v i ≤ (3 : ℝ) * u i) →
    (∑ i : Fin n, (v i) ^ 2) + (3 : ℝ) * (∑ i : Fin n, (u i) ^ 2) ≤ (4 : ℝ) * (∑ i : Fin n, u i * v i)

-- Prove `theorem target_theorem : target_conjecture := ...` by combining the verified upstream `W10DiazMetcalfSlope1x3Dag.*` modules:
theorem target_theorem : target_conjecture :=
  W10DiazMetcalfSlope1x3Dag.ReductionGate.reduction_gate_ok
    W10DiazMetcalfSlope1x3Dag.PointwiseConeFactorizationWitness.cone_factor_ok
    W10DiazMetcalfSlope1x3Dag.SumQuadraticSplitIdentityAdapter.sum_quad_split_ok
    W10DiazMetcalfSlope1x3Dag.PointwiseToGlobalDiazMetcalfSumAdapter.global_dm_sum_ok

#print axioms target_theorem

end SharpBounds
