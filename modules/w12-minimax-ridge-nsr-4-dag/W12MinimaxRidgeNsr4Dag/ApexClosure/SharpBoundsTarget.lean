import W12MinimaxRidgeNsr4Dag.Specs
import W12MinimaxRidgeNsr4Dag.ZeroMeanShrinkageBiasVarianceIdentityWitness
import W12MinimaxRidgeNsr4Dag.BoundedSignalAndNoiseMomentSumAdapter
import W12MinimaxRidgeNsr4Dag.IdentityToInequalityRiskTransferAdapter
import W12MinimaxRidgeNsr4Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (d n : ℕ) (θ : Fin d → ℝ) (prob : Fin n → ℝ) (ξ : Fin n → Fin d → ℝ),
    (∑ i : Fin d, (θ i) ^ 2) ≤ (1 : ℝ) →
    (∀ s : Fin n, 0 ≤ prob s) → (∑ s : Fin n, prob s) = 1 →
    (∀ i : Fin d, (∑ s : Fin n, prob s * ξ s i) = 0) →
    (∑ s : Fin n, prob s * (∑ i : Fin d, (ξ s i) ^ 2)) ≤ (4 : ℝ) →
    (∑ s : Fin n, prob s * (∑ i : Fin d, (((1 : ℝ) / (5 : ℝ)) * (θ i + ξ s i) - θ i) ^ 2)) ≤ ((4 : ℝ) / (5 : ℝ))

theorem target_theorem : target_conjecture :=
  W12MinimaxRidgeNsr4Dag.ReductionGate.reduction_gate_ok
    W12MinimaxRidgeNsr4Dag.ZeroMeanShrinkageBiasVarianceIdentityWitness.ridge_bias_var_id_ok
    W12MinimaxRidgeNsr4Dag.BoundedSignalAndNoiseMomentSumAdapter.signal_noise_cap_ok
    W12MinimaxRidgeNsr4Dag.IdentityToInequalityRiskTransferAdapter.risk_transfer_ok

end SharpBounds
