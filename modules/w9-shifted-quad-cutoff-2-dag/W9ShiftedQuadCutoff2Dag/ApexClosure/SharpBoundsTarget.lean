/- CrowdSharp Constructive Sub-DAG Sink Module: `W9ShiftedQuadCutoff2Dag.ApexClosure`
   Role: Top-level .olean assembly sink importing W9ShiftedQuadCutoff2Dag building blocks to close summit-w9-shifted-inverse-quadratic-tail-cutoff-2
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry, 0 native_decide)
   Required Export: `theorem target_theorem : target_conjecture` inside `namespace SharpBounds` -/

import W9ShiftedQuadCutoff2Dag.Specs
import W9ShiftedQuadCutoff2Dag.ShiftedQuadraticPartialFractionStepWitness
import W9ShiftedQuadCutoff2Dag.TwoStrideTelescopingExactSumWitness
import W9ShiftedQuadCutoff2Dag.BelowStartEmptyAndPositiveTailDropAdapter
import W9ShiftedQuadCutoff2Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ M : ℕ,
    (∑ m ∈ Finset.Icc (3) M, (1 : ℝ) / (((m : ℝ)) * ((m : ℝ) + 2))) ≤ ((7 : ℝ) / (24 : ℝ))

-- Prove `theorem target_theorem : target_conjecture := ...` by combining the verified upstream `W9ShiftedQuadCutoff2Dag.*` modules:
theorem target_theorem : target_conjecture :=
  W9ShiftedQuadCutoff2Dag.ReductionGate.reduction_gate_ok
    W9ShiftedQuadCutoff2Dag.ShiftedQuadraticPartialFractionStepWitness.partial_frac_step_ok
    W9ShiftedQuadCutoff2Dag.TwoStrideTelescopingExactSumWitness.two_stride_tele_ok
    W9ShiftedQuadCutoff2Dag.BelowStartEmptyAndPositiveTailDropAdapter.tail_drop_ceil_ok

#print axioms target_theorem

end SharpBounds
