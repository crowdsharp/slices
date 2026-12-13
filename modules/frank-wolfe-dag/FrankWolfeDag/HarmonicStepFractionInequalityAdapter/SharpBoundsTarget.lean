import FrankWolfeDag.Specs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open scoped Classical

namespace FrankWolfeDag.HarmonicStepFractionInequalityAdapter


theorem harmonic_step_frac_ok : FrankWolfeDag.Specs.HarmonicStepFractionInequalityAdapterSpec := by
  intro t
  have h₂ : (0 : ℝ) < (t : ℝ) + 2 := by positivity
  have h₃ : (0 : ℝ) < ((t : ℝ) + 1) + 2 := by positivity
  field_simp [h₂.ne', h₃.ne']
  nlinarith

end FrankWolfeDag.HarmonicStepFractionInequalityAdapter
