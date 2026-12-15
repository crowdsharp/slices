import W10DiazMetcalfSlope1x5Dag.Specs
import W10DiazMetcalfSlope1x5Dag.PointwiseConeFactorizationWitness
import W10DiazMetcalfSlope1x5Dag.SumQuadraticSplitIdentityAdapter
import W10DiazMetcalfSlope1x5Dag.PointwiseToGlobalDiazMetcalfSumAdapter
import W10DiazMetcalfSlope1x5Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (n : ℕ) (u v : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ u i ∧ u i ≤ v i ∧ v i ≤ (5 : ℝ) * u i) →
    (∑ i : Fin n, (v i) ^ 2) + (5 : ℝ) * (∑ i : Fin n, (u i) ^ 2) ≤ (6 : ℝ) * (∑ i : Fin n, u i * v i)

example : target_conjecture = W10DiazMetcalfSlope1x5Dag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
  W10DiazMetcalfSlope1x5Dag.ReductionGate.reduction_gate_ok
    W10DiazMetcalfSlope1x5Dag.PointwiseConeFactorizationWitness.cone_factor_ok
    W10DiazMetcalfSlope1x5Dag.SumQuadraticSplitIdentityAdapter.sum_quad_split_ok
    W10DiazMetcalfSlope1x5Dag.PointwiseToGlobalDiazMetcalfSumAdapter.global_dm_sum_ok

end SharpBounds
