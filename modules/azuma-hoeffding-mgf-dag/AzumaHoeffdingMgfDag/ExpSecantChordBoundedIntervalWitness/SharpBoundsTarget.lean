import AzumaHoeffdingMgfDag.Specs
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped Classical

namespace AzumaHoeffdingMgfDag.ExpSecantChordBoundedIntervalWitness


theorem exp_secant_chord_ok : AzumaHoeffdingMgfDag.Specs.ExpSecantChordBoundedIntervalWitnessSpec := by
  intro u c s hc hu
  let a := (c + u) / (2 * c)
  let b := (c - u) / (2 * c)
  have hden : 0 < 2 * c := by linarith
  have ha : 0 ≤ a := div_nonneg (by linarith only [(abs_le.mp hu).1]) hden.le
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr (abs_le.mp hu).2) hden.le
  have hab : a + b = 1 := by
    dsimp [a, b]
    field_simp [hc.ne'] <;> ring
  have hcombo : a * (s * c) + b * (-s * c) = s * u := by
    dsimp [a, b]
    field_simp [hc.ne']
    <;> ring
  have h := convexOn_exp.2 (Set.mem_univ (s * c)) (Set.mem_univ (-s * c)) ha hb hab
  simp only [smul_eq_mul, hcombo] at h
  refine h.trans_eq ?_
  dsimp [a, b]
  field_simp [hc.ne']
  <;> ring

end AzumaHoeffdingMgfDag.ExpSecantChordBoundedIntervalWitness
