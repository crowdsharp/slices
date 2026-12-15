import W11ProphetCapH6Dag.Specs
import W11ProphetCapH6Dag.OptimalProphetThresholdInUnitIntervalWitness
import W11ProphetCapH6Dag.ProphetCompetitiveExactAlgebraicIdentityAdapter
import W11ProphetCapH6Dag.EqualityToInequalityProphetAdapter
import W11ProphetCapH6Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ ∀ α : ℝ,
    0 ≤ α → α ≤ 1 →
    ((6 : ℝ) / (11 : ℝ)) * (1 + α * (5 : ℝ)) ≤ θ + (1 - θ) * α * (6 : ℝ)

theorem target_theorem : target_conjecture :=
  W11ProphetCapH6Dag.ReductionGate.reduction_gate_ok
    W11ProphetCapH6Dag.OptimalProphetThresholdInUnitIntervalWitness.prophet_theta_unit_ok
    W11ProphetCapH6Dag.ProphetCompetitiveExactAlgebraicIdentityAdapter.prophet_exact_id_ok
    W11ProphetCapH6Dag.EqualityToInequalityProphetAdapter.eq_to_le_prophet_ok

end SharpBounds
