import W9ShiftedQuadCutoff3Dag.Specs
import W9ShiftedQuadCutoff3Dag.ShiftedQuadraticPartialFractionStepWitness
import W9ShiftedQuadCutoff3Dag.TwoStrideTelescopingExactSumWitness
import W9ShiftedQuadCutoff3Dag.BelowStartEmptyAndPositiveTailDropAdapter
import W9ShiftedQuadCutoff3Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ M : ℕ,
    (∑ m ∈ Finset.Icc (4) M, (1 : ℝ) / (((m : ℝ)) * ((m : ℝ) + 2))) ≤ ((9 : ℝ) / (40 : ℝ))

example : target_conjecture = W9ShiftedQuadCutoff3Dag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
  W9ShiftedQuadCutoff3Dag.ReductionGate.reduction_gate_ok
    W9ShiftedQuadCutoff3Dag.ShiftedQuadraticPartialFractionStepWitness.partial_frac_step_ok
    W9ShiftedQuadCutoff3Dag.TwoStrideTelescopingExactSumWitness.two_stride_tele_ok
    W9ShiftedQuadCutoff3Dag.BelowStartEmptyAndPositiveTailDropAdapter.tail_drop_ceil_ok

end SharpBounds
