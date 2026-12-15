import W11ProphetCapH9Dag.Specs
import W11ProphetCapH9Dag.OptimalProphetThresholdInUnitIntervalWitness
import W11ProphetCapH9Dag.ProphetCompetitiveExactAlgebraicIdentityAdapter
import W11ProphetCapH9Dag.EqualityToInequalityProphetAdapter
import W11ProphetCapH9Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ ∀ α : ℝ,
    0 ≤ α → α ≤ 1 →
    ((9 : ℝ) / (17 : ℝ)) * (1 + α * (8 : ℝ)) ≤ θ + (1 - θ) * α * (9 : ℝ)

theorem target_theorem : target_conjecture :=
  W11ProphetCapH9Dag.ReductionGate.reduction_gate_ok
    W11ProphetCapH9Dag.OptimalProphetThresholdInUnitIntervalWitness.prophet_theta_unit_ok
    W11ProphetCapH9Dag.ProphetCompetitiveExactAlgebraicIdentityAdapter.prophet_exact_id_ok
    W11ProphetCapH9Dag.EqualityToInequalityProphetAdapter.eq_to_le_prophet_ok

end SharpBounds
