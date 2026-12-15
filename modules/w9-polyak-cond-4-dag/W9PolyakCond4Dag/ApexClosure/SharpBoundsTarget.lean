import W9PolyakCond4Dag.Specs
import W9PolyakCond4Dag.GradientStepQuadraticSumExpansionAdapter
import W9PolyakCond4Dag.OptimalStepContractionFactorIdentityAdapter
import W9PolyakCond4Dag.CocoerciveEtaSquaredCrossCancellationWitness
import W9PolyakCond4Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (d : ℕ) (u v : Fin d → ℝ),
    (4 : ℝ) * (∑ i : Fin d, (u i) ^ 2) + (∑ i : Fin d, (v i) ^ 2) ≤ (5 : ℝ) * (∑ i : Fin d, u i * v i) →
    (∑ i : Fin d, (u i - ((2 : ℝ) / (5 : ℝ)) * v i) ^ 2) ≤ ((9 : ℝ) / (25 : ℝ)) * (∑ i : Fin d, (u i) ^ 2)

example : target_conjecture = W9PolyakCond4Dag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
  W9PolyakCond4Dag.ReductionGate.reduction_gate_ok
    W9PolyakCond4Dag.GradientStepQuadraticSumExpansionAdapter.grad_step_quad_exp_ok
    W9PolyakCond4Dag.OptimalStepContractionFactorIdentityAdapter.opt_step_factor_id_ok
    W9PolyakCond4Dag.CocoerciveEtaSquaredCrossCancellationWitness.cocoercive_cross_cancel_ok

end SharpBounds
