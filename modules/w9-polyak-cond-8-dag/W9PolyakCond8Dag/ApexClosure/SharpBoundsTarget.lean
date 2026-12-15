/- CrowdSharp Constructive Sub-DAG Sink Module: `W9PolyakCond8Dag.ApexClosure`
   Role: Top-level .olean assembly sink importing W9PolyakCond8Dag building blocks to close summit-w9-polyak-cocoercive-gradient-contraction-cond-8
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry, 0 native_decide)
   Required Export: `theorem target_theorem : target_conjecture` inside `namespace SharpBounds` -/

import W9PolyakCond8Dag.Specs
import W9PolyakCond8Dag.GradientStepQuadraticSumExpansionAdapter
import W9PolyakCond8Dag.OptimalStepContractionFactorIdentityAdapter
import W9PolyakCond8Dag.CocoerciveEtaSquaredCrossCancellationWitness
import W9PolyakCond8Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (d : ℕ) (u v : Fin d → ℝ),
    (8 : ℝ) * (∑ i : Fin d, (u i) ^ 2) + (∑ i : Fin d, (v i) ^ 2) ≤ (9 : ℝ) * (∑ i : Fin d, u i * v i) →
    (∑ i : Fin d, (u i - ((2 : ℝ) / (9 : ℝ)) * v i) ^ 2) ≤ ((49 : ℝ) / (81 : ℝ)) * (∑ i : Fin d, (u i) ^ 2)

-- Prove `theorem target_theorem : target_conjecture := ...` by combining the verified upstream `W9PolyakCond8Dag.*` modules:
theorem target_theorem : target_conjecture :=
  W9PolyakCond8Dag.ReductionGate.reduction_gate_ok
    W9PolyakCond8Dag.GradientStepQuadraticSumExpansionAdapter.grad_step_quad_exp_ok
    W9PolyakCond8Dag.OptimalStepContractionFactorIdentityAdapter.opt_step_factor_id_ok
    W9PolyakCond8Dag.CocoerciveEtaSquaredCrossCancellationWitness.cocoercive_cross_cancel_ok

#print axioms target_theorem

end SharpBounds
