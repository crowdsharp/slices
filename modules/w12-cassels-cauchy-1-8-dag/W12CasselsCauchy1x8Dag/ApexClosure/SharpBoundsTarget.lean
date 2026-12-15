import W12CasselsCauchy1x8Dag.Specs
import W12CasselsCauchy1x8Dag.PointwiseCasselsConeEnvelopeWitness
import W12CasselsCauchy1x8Dag.WeightedCasselsLinearSumAdapter
import W12CasselsCauchy1x8Dag.AmGmQuadraticProductCeilingAdapter
import W12CasselsCauchy1x8Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (n : ℕ) (w x y : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i ∧ 0 ≤ y i ∧ y i ≤ x i ∧ x i ≤ (8 : ℝ) * y i) →
    (∑ i : Fin n, w i * (x i) ^ 2) * (∑ i : Fin n, w i * (y i) ^ 2) ≤
      ((81 : ℝ) / (32 : ℝ)) * (∑ i : Fin n, w i * x i * y i) ^ 2

theorem target_theorem : target_conjecture :=
  W12CasselsCauchy1x8Dag.ReductionGate.reduction_gate_ok
    W12CasselsCauchy1x8Dag.PointwiseCasselsConeEnvelopeWitness.cassels_cone_env_ok
    W12CasselsCauchy1x8Dag.WeightedCasselsLinearSumAdapter.weighted_cassels_sum_ok
    W12CasselsCauchy1x8Dag.AmGmQuadraticProductCeilingAdapter.amgm_prod_ceil_ok

end SharpBounds
