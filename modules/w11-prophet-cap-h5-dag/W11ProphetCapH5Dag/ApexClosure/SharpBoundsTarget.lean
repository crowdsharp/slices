/- CrowdSharp Constructive Sub-DAG Sink Module: `W11ProphetCapH5Dag.ApexClosure`
   Role: Top-level .olean assembly sink importing W11ProphetCapH5Dag building blocks to close summit-w11-prophet-inequality-bounded-cap-h5
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry, 0 native_decide)
   Required Export: `theorem target_theorem : target_conjecture` inside `namespace SharpBounds` -/

import W11ProphetCapH5Dag.Specs
import W11ProphetCapH5Dag.OptimalProphetThresholdInUnitIntervalWitness
import W11ProphetCapH5Dag.ProphetCompetitiveExactAlgebraicIdentityAdapter
import W11ProphetCapH5Dag.EqualityToInequalityProphetAdapter
import W11ProphetCapH5Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ ∀ α : ℝ,
    0 ≤ α → α ≤ 1 →
    ((5 : ℝ) / (9 : ℝ)) * (1 + α * (4 : ℝ)) ≤ θ + (1 - θ) * α * (5 : ℝ)

example : target_conjecture = W11ProphetCapH5Dag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
  W11ProphetCapH5Dag.ReductionGate.reduction_gate_ok
    W11ProphetCapH5Dag.OptimalProphetThresholdInUnitIntervalWitness.prophet_theta_unit_ok
    W11ProphetCapH5Dag.ProphetCompetitiveExactAlgebraicIdentityAdapter.prophet_exact_id_ok
    W11ProphetCapH5Dag.EqualityToInequalityProphetAdapter.eq_to_le_prophet_ok

end SharpBounds

#print axioms SharpBounds.target_theorem
