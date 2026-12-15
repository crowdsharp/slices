import W10DiazMetcalfSlope1x8Dag.Specs
import W10DiazMetcalfSlope1x8Dag.PointwiseConeFactorizationWitness
import W10DiazMetcalfSlope1x8Dag.SumQuadraticSplitIdentityAdapter
import W10DiazMetcalfSlope1x8Dag.PointwiseToGlobalDiazMetcalfSumAdapter
import W10DiazMetcalfSlope1x8Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (n : ℕ) (u v : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ u i ∧ u i ≤ v i ∧ v i ≤ (8 : ℝ) * u i) →
    (∑ i : Fin n, (v i) ^ 2) + (8 : ℝ) * (∑ i : Fin n, (u i) ^ 2) ≤ (9 : ℝ) * (∑ i : Fin n, u i * v i)

example : target_conjecture = W10DiazMetcalfSlope1x8Dag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
  W10DiazMetcalfSlope1x8Dag.ReductionGate.reduction_gate_ok
    W10DiazMetcalfSlope1x8Dag.PointwiseConeFactorizationWitness.cone_factor_ok
    W10DiazMetcalfSlope1x8Dag.SumQuadraticSplitIdentityAdapter.sum_quad_split_ok
    W10DiazMetcalfSlope1x8Dag.PointwiseToGlobalDiazMetcalfSumAdapter.global_dm_sum_ok

end SharpBounds
