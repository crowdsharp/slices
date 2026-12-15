import W10DiazMetcalfSlope1x9Dag.Specs
import W10DiazMetcalfSlope1x9Dag.PointwiseConeFactorizationWitness
import W10DiazMetcalfSlope1x9Dag.SumQuadraticSplitIdentityAdapter
import W10DiazMetcalfSlope1x9Dag.PointwiseToGlobalDiazMetcalfSumAdapter
import W10DiazMetcalfSlope1x9Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (n : ℕ) (u v : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ u i ∧ u i ≤ v i ∧ v i ≤ (9 : ℝ) * u i) →
    (∑ i : Fin n, (v i) ^ 2) + (9 : ℝ) * (∑ i : Fin n, (u i) ^ 2) ≤ (10 : ℝ) * (∑ i : Fin n, u i * v i)

example : target_conjecture = W10DiazMetcalfSlope1x9Dag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
  W10DiazMetcalfSlope1x9Dag.ReductionGate.reduction_gate_ok
    W10DiazMetcalfSlope1x9Dag.PointwiseConeFactorizationWitness.cone_factor_ok
    W10DiazMetcalfSlope1x9Dag.SumQuadraticSplitIdentityAdapter.sum_quad_split_ok
    W10DiazMetcalfSlope1x9Dag.PointwiseToGlobalDiazMetcalfSumAdapter.global_dm_sum_ok

end SharpBounds
