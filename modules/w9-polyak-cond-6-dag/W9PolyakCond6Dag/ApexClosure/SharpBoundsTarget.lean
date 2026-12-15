/- CrowdSharp Constructive Sub-DAG Sink Module: `W9PolyakCond6Dag.ApexClosure`
   Role: Top-level .olean assembly sink importing W9PolyakCond6Dag building blocks to close summit-w9-polyak-cocoercive-gradient-contraction-cond-6
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry, 0 native_decide)
   Required Export: `theorem target_theorem : target_conjecture` inside `namespace SharpBounds` -/

import W9PolyakCond6Dag.Specs
import W9PolyakCond6Dag.GradientStepQuadraticSumExpansionAdapter
import W9PolyakCond6Dag.OptimalStepContractionFactorIdentityAdapter
import W9PolyakCond6Dag.CocoerciveEtaSquaredCrossCancellationWitness
import W9PolyakCond6Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (d : ℕ) (u v : Fin d → ℝ),
    (6 : ℝ) * (∑ i : Fin d, (u i) ^ 2) + (∑ i : Fin d, (v i) ^ 2) ≤ (7 : ℝ) * (∑ i : Fin d, u i * v i) →
    (∑ i : Fin d, (u i - ((2 : ℝ) / (7 : ℝ)) * v i) ^ 2) ≤ ((25 : ℝ) / (49 : ℝ)) * (∑ i : Fin d, (u i) ^ 2)

-- Prove `theorem target_theorem : target_conjecture := ...` by combining the verified upstream `W9PolyakCond6Dag.*` modules:
theorem target_theorem : target_conjecture :=
  W9PolyakCond6Dag.ReductionGate.reduction_gate_ok
    W9PolyakCond6Dag.GradientStepQuadraticSumExpansionAdapter.grad_step_quad_exp_ok
    W9PolyakCond6Dag.OptimalStepContractionFactorIdentityAdapter.opt_step_factor_id_ok
    W9PolyakCond6Dag.CocoerciveEtaSquaredCrossCancellationWitness.cocoercive_cross_cancel_ok

#print axioms target_theorem

end SharpBounds
