import W9ShiftedQuadCutoff7Dag.Specs
import W9ShiftedQuadCutoff7Dag.ShiftedQuadraticPartialFractionStepWitness
import W9ShiftedQuadCutoff7Dag.TwoStrideTelescopingExactSumWitness
import W9ShiftedQuadCutoff7Dag.BelowStartEmptyAndPositiveTailDropAdapter
import W9ShiftedQuadCutoff7Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ M : ℕ,
    (∑ m ∈ Finset.Icc (8) M, (1 : ℝ) / (((m : ℝ)) * ((m : ℝ) + 2))) ≤ ((17 : ℝ) / (144 : ℝ))

example : target_conjecture = W9ShiftedQuadCutoff7Dag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
  W9ShiftedQuadCutoff7Dag.ReductionGate.reduction_gate_ok
    W9ShiftedQuadCutoff7Dag.ShiftedQuadraticPartialFractionStepWitness.partial_frac_step_ok
    W9ShiftedQuadCutoff7Dag.TwoStrideTelescopingExactSumWitness.two_stride_tele_ok
    W9ShiftedQuadCutoff7Dag.BelowStartEmptyAndPositiveTailDropAdapter.tail_drop_ceil_ok

end SharpBounds
