import W9ShiftedQuadCutoff6Dag.Specs
import W9ShiftedQuadCutoff6Dag.ShiftedQuadraticPartialFractionStepWitness
import W9ShiftedQuadCutoff6Dag.TwoStrideTelescopingExactSumWitness
import W9ShiftedQuadCutoff6Dag.BelowStartEmptyAndPositiveTailDropAdapter
import W9ShiftedQuadCutoff6Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ M : ℕ,
    (∑ m ∈ Finset.Icc (7) M, (1 : ℝ) / (((m : ℝ)) * ((m : ℝ) + 2))) ≤ ((15 : ℝ) / (112 : ℝ))

example : target_conjecture = W9ShiftedQuadCutoff6Dag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
  W9ShiftedQuadCutoff6Dag.ReductionGate.reduction_gate_ok
    W9ShiftedQuadCutoff6Dag.ShiftedQuadraticPartialFractionStepWitness.partial_frac_step_ok
    W9ShiftedQuadCutoff6Dag.TwoStrideTelescopingExactSumWitness.two_stride_tele_ok
    W9ShiftedQuadCutoff6Dag.BelowStartEmptyAndPositiveTailDropAdapter.tail_drop_ceil_ok

end SharpBounds
