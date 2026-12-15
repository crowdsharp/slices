import W12CasselsCauchy1x9Dag.Specs
import W12CasselsCauchy1x9Dag.PointwiseCasselsConeEnvelopeWitness
import W12CasselsCauchy1x9Dag.WeightedCasselsLinearSumAdapter
import W12CasselsCauchy1x9Dag.AmGmQuadraticProductCeilingAdapter
import W12CasselsCauchy1x9Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (n : ℕ) (w x y : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i ∧ 0 ≤ y i ∧ y i ≤ x i ∧ x i ≤ (9 : ℝ) * y i) →
    (∑ i : Fin n, w i * (x i) ^ 2) * (∑ i : Fin n, w i * (y i) ^ 2) ≤
      ((25 : ℝ) / (9 : ℝ)) * (∑ i : Fin n, w i * x i * y i) ^ 2

theorem target_theorem : target_conjecture :=
  W12CasselsCauchy1x9Dag.ReductionGate.reduction_gate_ok
    W12CasselsCauchy1x9Dag.PointwiseCasselsConeEnvelopeWitness.cassels_cone_env_ok
    W12CasselsCauchy1x9Dag.WeightedCasselsLinearSumAdapter.weighted_cassels_sum_ok
    W12CasselsCauchy1x9Dag.AmGmQuadraticProductCeilingAdapter.amgm_prod_ceil_ok

end SharpBounds
