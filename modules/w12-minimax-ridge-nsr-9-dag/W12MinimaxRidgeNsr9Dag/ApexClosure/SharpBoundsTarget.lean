import W12MinimaxRidgeNsr9Dag.Specs
import W12MinimaxRidgeNsr9Dag.ZeroMeanShrinkageBiasVarianceIdentityWitness
import W12MinimaxRidgeNsr9Dag.BoundedSignalAndNoiseMomentSumAdapter
import W12MinimaxRidgeNsr9Dag.IdentityToInequalityRiskTransferAdapter
import W12MinimaxRidgeNsr9Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (d n : ℕ) (θ : Fin d → ℝ) (prob : Fin n → ℝ) (ξ : Fin n → Fin d → ℝ),
    (∑ i : Fin d, (θ i) ^ 2) ≤ (1 : ℝ) →
    (∀ s : Fin n, 0 ≤ prob s) → (∑ s : Fin n, prob s) = 1 →
    (∀ i : Fin d, (∑ s : Fin n, prob s * ξ s i) = 0) →
    (∑ s : Fin n, prob s * (∑ i : Fin d, (ξ s i) ^ 2)) ≤ (9 : ℝ) →
    (∑ s : Fin n, prob s * (∑ i : Fin d, (((1 : ℝ) / (10 : ℝ)) * (θ i + ξ s i) - θ i) ^ 2)) ≤ ((9 : ℝ) / (10 : ℝ))

theorem target_theorem : target_conjecture :=
  W12MinimaxRidgeNsr9Dag.ReductionGate.reduction_gate_ok
    W12MinimaxRidgeNsr9Dag.ZeroMeanShrinkageBiasVarianceIdentityWitness.ridge_bias_var_id_ok
    W12MinimaxRidgeNsr9Dag.BoundedSignalAndNoiseMomentSumAdapter.signal_noise_cap_ok
    W12MinimaxRidgeNsr9Dag.IdentityToInequalityRiskTransferAdapter.risk_transfer_ok

end SharpBounds
