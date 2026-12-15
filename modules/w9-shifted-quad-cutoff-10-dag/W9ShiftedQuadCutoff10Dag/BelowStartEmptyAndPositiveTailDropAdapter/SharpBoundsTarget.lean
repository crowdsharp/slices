import W9ShiftedQuadCutoff10Dag.Specs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open scoped Classical

namespace W9ShiftedQuadCutoff10Dag.BelowStartEmptyAndPositiveTailDropAdapter


theorem tail_drop_ceil_ok : W9ShiftedQuadCutoff10Dag.Specs.BelowStartEmptyAndPositiveTailDropAdapterSpec := by
  constructor
  · intro M hM
    rw [Finset.Icc_eq_empty_of_lt hM, Finset.sum_empty]
    norm_num
  · intro M
    have h₁ : (0 : ℝ) ≤ 1 / ((M : ℝ) + 1) := by positivity
    have h₂ : (0 : ℝ) ≤ 1 / ((M : ℝ) + 2) := by positivity
    linarith only [h₁, h₂]

end W9ShiftedQuadCutoff10Dag.BelowStartEmptyAndPositiveTailDropAdapter
