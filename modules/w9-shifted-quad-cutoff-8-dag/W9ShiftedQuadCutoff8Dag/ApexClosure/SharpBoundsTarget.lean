import W9ShiftedQuadCutoff8Dag.Specs
import W9ShiftedQuadCutoff8Dag.ShiftedQuadraticPartialFractionStepWitness
import W9ShiftedQuadCutoff8Dag.TwoStrideTelescopingExactSumWitness
import W9ShiftedQuadCutoff8Dag.BelowStartEmptyAndPositiveTailDropAdapter
import W9ShiftedQuadCutoff8Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ M : ℕ,
    (∑ m ∈ Finset.Icc (9) M, (1 : ℝ) / (((m : ℝ)) * ((m : ℝ) + 2))) ≤ ((19 : ℝ) / (180 : ℝ))

example : target_conjecture = W9ShiftedQuadCutoff8Dag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
  W9ShiftedQuadCutoff8Dag.ReductionGate.reduction_gate_ok
    W9ShiftedQuadCutoff8Dag.ShiftedQuadraticPartialFractionStepWitness.partial_frac_step_ok
    W9ShiftedQuadCutoff8Dag.TwoStrideTelescopingExactSumWitness.two_stride_tele_ok
    W9ShiftedQuadCutoff8Dag.BelowStartEmptyAndPositiveTailDropAdapter.tail_drop_ceil_ok

end SharpBounds
