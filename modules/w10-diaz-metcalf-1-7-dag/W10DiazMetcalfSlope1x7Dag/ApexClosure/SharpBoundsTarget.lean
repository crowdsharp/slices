import W10DiazMetcalfSlope1x7Dag.Specs
import W10DiazMetcalfSlope1x7Dag.PointwiseConeFactorizationWitness
import W10DiazMetcalfSlope1x7Dag.SumQuadraticSplitIdentityAdapter
import W10DiazMetcalfSlope1x7Dag.PointwiseToGlobalDiazMetcalfSumAdapter
import W10DiazMetcalfSlope1x7Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (n : ℕ) (u v : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ u i ∧ u i ≤ v i ∧ v i ≤ (7 : ℝ) * u i) →
    (∑ i : Fin n, (v i) ^ 2) + (7 : ℝ) * (∑ i : Fin n, (u i) ^ 2) ≤ (8 : ℝ) * (∑ i : Fin n, u i * v i)

example : target_conjecture = W10DiazMetcalfSlope1x7Dag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
  W10DiazMetcalfSlope1x7Dag.ReductionGate.reduction_gate_ok
    W10DiazMetcalfSlope1x7Dag.PointwiseConeFactorizationWitness.cone_factor_ok
    W10DiazMetcalfSlope1x7Dag.SumQuadraticSplitIdentityAdapter.sum_quad_split_ok
    W10DiazMetcalfSlope1x7Dag.PointwiseToGlobalDiazMetcalfSumAdapter.global_dm_sum_ok

end SharpBounds
