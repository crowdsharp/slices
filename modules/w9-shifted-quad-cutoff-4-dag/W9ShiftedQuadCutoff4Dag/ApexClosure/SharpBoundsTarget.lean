import W9ShiftedQuadCutoff4Dag.Specs
import W9ShiftedQuadCutoff4Dag.ShiftedQuadraticPartialFractionStepWitness
import W9ShiftedQuadCutoff4Dag.TwoStrideTelescopingExactSumWitness
import W9ShiftedQuadCutoff4Dag.BelowStartEmptyAndPositiveTailDropAdapter
import W9ShiftedQuadCutoff4Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ M : ℕ,
    (∑ m ∈ Finset.Icc (5) M, (1 : ℝ) / (((m : ℝ)) * ((m : ℝ) + 2))) ≤ ((11 : ℝ) / (60 : ℝ))

example : target_conjecture = W9ShiftedQuadCutoff4Dag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
  W9ShiftedQuadCutoff4Dag.ReductionGate.reduction_gate_ok
    W9ShiftedQuadCutoff4Dag.ShiftedQuadraticPartialFractionStepWitness.partial_frac_step_ok
    W9ShiftedQuadCutoff4Dag.TwoStrideTelescopingExactSumWitness.two_stride_tele_ok
    W9ShiftedQuadCutoff4Dag.BelowStartEmptyAndPositiveTailDropAdapter.tail_drop_ceil_ok

end SharpBounds
