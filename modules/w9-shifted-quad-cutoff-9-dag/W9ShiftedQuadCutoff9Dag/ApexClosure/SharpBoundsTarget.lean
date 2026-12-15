import W9ShiftedQuadCutoff9Dag.Specs
import W9ShiftedQuadCutoff9Dag.ShiftedQuadraticPartialFractionStepWitness
import W9ShiftedQuadCutoff9Dag.TwoStrideTelescopingExactSumWitness
import W9ShiftedQuadCutoff9Dag.BelowStartEmptyAndPositiveTailDropAdapter
import W9ShiftedQuadCutoff9Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ M : ℕ,
    (∑ m ∈ Finset.Icc (10) M, (1 : ℝ) / (((m : ℝ)) * ((m : ℝ) + 2))) ≤ ((21 : ℝ) / (220 : ℝ))

example : target_conjecture = W9ShiftedQuadCutoff9Dag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
  W9ShiftedQuadCutoff9Dag.ReductionGate.reduction_gate_ok
    W9ShiftedQuadCutoff9Dag.ShiftedQuadraticPartialFractionStepWitness.partial_frac_step_ok
    W9ShiftedQuadCutoff9Dag.TwoStrideTelescopingExactSumWitness.two_stride_tele_ok
    W9ShiftedQuadCutoff9Dag.BelowStartEmptyAndPositiveTailDropAdapter.tail_drop_ceil_ok

end SharpBounds
