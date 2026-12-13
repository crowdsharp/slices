import W9ShiftedQuadCutoff10Dag.Specs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open scoped Classical

namespace W9ShiftedQuadCutoff10Dag.ShiftedQuadraticPartialFractionStepWitness


theorem partial_frac_step_ok : W9ShiftedQuadCutoff10Dag.Specs.ShiftedQuadraticPartialFractionStepWitnessSpec := by
  intro m hm
  have h₀ : 0 < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have h₂ : 0 < (m : ℝ) + 2 := by positivity
  field_simp [h₀.ne', h₂.ne']
  ring

end W9ShiftedQuadCutoff10Dag.ShiftedQuadraticPartialFractionStepWitness
