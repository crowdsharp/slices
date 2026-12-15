import W9ShiftedQuadCutoff2Dag.Specs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace W9ShiftedQuadCutoff2Dag.ShiftedQuadraticPartialFractionStepWitness

theorem partial_frac_step_ok : Specs.ShiftedQuadraticPartialFractionStepWitnessSpec := by
  intro m hm
  have hm_pos : 0 < (m : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < (3 : ℕ)) hm)
  have hshift : 0 < (m : ℝ) + 2 := add_pos hm_pos two_pos
  field_simp [ne_of_gt hm_pos, ne_of_gt hshift]
  ring

#print axioms partial_frac_step_ok
end W9ShiftedQuadCutoff2Dag.ShiftedQuadraticPartialFractionStepWitness
