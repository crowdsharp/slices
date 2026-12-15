import W9ShiftedQuadCutoff5Dag.Specs
import W9ShiftedQuadCutoff5Dag.ShiftedQuadraticPartialFractionStepWitness
import W9ShiftedQuadCutoff5Dag.TwoStrideTelescopingExactSumWitness
import W9ShiftedQuadCutoff5Dag.BelowStartEmptyAndPositiveTailDropAdapter
import W9ShiftedQuadCutoff5Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ M : ℕ,
    (∑ m ∈ Finset.Icc (6) M, (1 : ℝ) / (((m : ℝ)) * ((m : ℝ) + 2))) ≤ ((13 : ℝ) / (84 : ℝ))

example : target_conjecture = W9ShiftedQuadCutoff5Dag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
  W9ShiftedQuadCutoff5Dag.ReductionGate.reduction_gate_ok
    W9ShiftedQuadCutoff5Dag.ShiftedQuadraticPartialFractionStepWitness.partial_frac_step_ok
    W9ShiftedQuadCutoff5Dag.TwoStrideTelescopingExactSumWitness.two_stride_tele_ok
    W9ShiftedQuadCutoff5Dag.BelowStartEmptyAndPositiveTailDropAdapter.tail_drop_ceil_ok

end SharpBounds
