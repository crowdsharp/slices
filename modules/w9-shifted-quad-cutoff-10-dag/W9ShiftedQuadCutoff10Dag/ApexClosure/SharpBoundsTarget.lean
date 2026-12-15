/- CrowdSharp Constructive Sub-DAG Sink Module: `W9ShiftedQuadCutoff10Dag.ApexClosure`
   Role: Top-level .olean assembly sink importing W9ShiftedQuadCutoff10Dag building blocks to close summit-w9-shifted-inverse-quadratic-tail-cutoff-10
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry, 0 native_decide)
   Required Export: `theorem target_theorem : target_conjecture` inside `namespace SharpBounds` -/

import W9ShiftedQuadCutoff10Dag.Specs
import W9ShiftedQuadCutoff10Dag.ShiftedQuadraticPartialFractionStepWitness
import W9ShiftedQuadCutoff10Dag.TwoStrideTelescopingExactSumWitness
import W9ShiftedQuadCutoff10Dag.BelowStartEmptyAndPositiveTailDropAdapter
import W9ShiftedQuadCutoff10Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ M : ℕ,
    (∑ m ∈ Finset.Icc (11) M, (1 : ℝ) / (((m : ℝ)) * ((m : ℝ) + 2))) ≤ ((23 : ℝ) / (264 : ℝ))

-- Prove `theorem target_theorem : target_conjecture := ...` by combining the verified upstream `W9ShiftedQuadCutoff10Dag.*` modules:
theorem target_theorem : target_conjecture :=
  W9ShiftedQuadCutoff10Dag.ReductionGate.reduction_gate_ok
    W9ShiftedQuadCutoff10Dag.ShiftedQuadraticPartialFractionStepWitness.partial_frac_step_ok
    W9ShiftedQuadCutoff10Dag.TwoStrideTelescopingExactSumWitness.two_stride_tele_ok
    W9ShiftedQuadCutoff10Dag.BelowStartEmptyAndPositiveTailDropAdapter.tail_drop_ceil_ok

#print axioms target_theorem

end SharpBounds
