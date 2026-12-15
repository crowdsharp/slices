import W9PolyakCond2Dag.Specs
import W9PolyakCond2Dag.GradientStepQuadraticSumExpansionAdapter
import W9PolyakCond2Dag.OptimalStepContractionFactorIdentityAdapter
import W9PolyakCond2Dag.CocoerciveEtaSquaredCrossCancellationWitness
import W9PolyakCond2Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (d : ℕ) (u v : Fin d → ℝ),
    (2 : ℝ) * (∑ i : Fin d, (u i) ^ 2) + (∑ i : Fin d, (v i) ^ 2) ≤ (3 : ℝ) * (∑ i : Fin d, u i * v i) →
    (∑ i : Fin d, (u i - ((2 : ℝ) / (3 : ℝ)) * v i) ^ 2) ≤ ((1 : ℝ) / (9 : ℝ)) * (∑ i : Fin d, (u i) ^ 2)

example : target_conjecture = W9PolyakCond2Dag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
  W9PolyakCond2Dag.ReductionGate.reduction_gate_ok
    W9PolyakCond2Dag.GradientStepQuadraticSumExpansionAdapter.grad_step_quad_exp_ok
    W9PolyakCond2Dag.OptimalStepContractionFactorIdentityAdapter.opt_step_factor_id_ok
    W9PolyakCond2Dag.CocoerciveEtaSquaredCrossCancellationWitness.cocoercive_cross_cancel_ok

end SharpBounds
