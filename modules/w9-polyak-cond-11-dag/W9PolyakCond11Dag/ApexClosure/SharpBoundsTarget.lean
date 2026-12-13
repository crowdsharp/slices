/- CrowdSharp Constructive Sub-DAG Sink Module: `W9PolyakCond11Dag.ApexClosure`
   Role: Top-level .olean assembly sink importing W9PolyakCond11Dag building blocks to close summit-w9-polyak-cocoercive-gradient-contraction-cond-11
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry, 0 native_decide)
   Required Export: `theorem target_theorem : target_conjecture` inside `namespace SharpBounds` -/

import W9PolyakCond11Dag.Specs
import W9PolyakCond11Dag.GradientStepQuadraticSumExpansionAdapter
import W9PolyakCond11Dag.OptimalStepContractionFactorIdentityAdapter
import W9PolyakCond11Dag.CocoerciveEtaSquaredCrossCancellationWitness
import W9PolyakCond11Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (d : ℕ) (u v : Fin d → ℝ),
    (11 : ℝ) * (∑ i : Fin d, (u i) ^ 2) + (∑ i : Fin d, (v i) ^ 2) ≤ (12 : ℝ) * (∑ i : Fin d, u i * v i) →
    (∑ i : Fin d, (u i - ((1 : ℝ) / (6 : ℝ)) * v i) ^ 2) ≤ ((25 : ℝ) / (36 : ℝ)) * (∑ i : Fin d, (u i) ^ 2)

-- Prove `theorem target_theorem : target_conjecture := ...` by combining the verified upstream `W9PolyakCond11Dag.*` modules:
theorem target_theorem : target_conjecture :=
  W9PolyakCond11Dag.ReductionGate.reduction_gate_ok
    W9PolyakCond11Dag.GradientStepQuadraticSumExpansionAdapter.grad_step_quad_exp_ok
    W9PolyakCond11Dag.OptimalStepContractionFactorIdentityAdapter.opt_step_factor_id_ok
    W9PolyakCond11Dag.CocoerciveEtaSquaredCrossCancellationWitness.cocoercive_cross_cancel_ok

#print axioms target_theorem

end SharpBounds
