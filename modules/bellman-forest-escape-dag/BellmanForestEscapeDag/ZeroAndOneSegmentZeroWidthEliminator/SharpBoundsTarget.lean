import BellmanForestEscapeDag.Specs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

namespace BellmanForestEscapeDag.ZeroAndOneSegmentZeroWidthEliminator

open Specs

private theorem perpendicular (a b : ℝ) :
    ∃ θ : ℝ, Real.cos θ * a + Real.sin θ * b = 0 := by
  by_cases hb : b = 0
  · exact ⟨Real.pi / 2, by simp [hb]⟩
  · let θ := Real.arctan (-a / b)
    refine ⟨θ, ?_⟩
    have htan : Real.tan θ = -a / b := Real.tan_arctan _
    rw [Real.tan_eq_sin_div_cos] at htan
    have hc : Real.cos θ ≠ 0 := (Real.cos_arctan_pos _).ne'
    field_simp [hc, hb] at htan
    linear_combination htan

theorem m01_zero_width_bellman_ok : ZeroAndOneSegmentZeroWidthEliminatorSpec := by
  intro m w hm h
  have hm' : m = 0 ∨ m = 1 := by omega
  rcases hm' with rfl | rfl
  · obtain ⟨i, j, hj⟩ := h 0
    have he : i = j := Fin.ext (by have hi := i.isLt; have hj := j.isLt; omega)
    simp only [he, sub_self, mul_zero, add_zero] at hj
    linarith only [hj]
  · obtain ⟨θ, hθ⟩ := perpendicular (w 1 0 - w 0 0) (w 1 1 - w 0 1)
    obtain ⟨i, j, hj⟩ := h θ
    fin_cases i <;> fin_cases j
    · simp only [sub_self, mul_zero, add_zero] at hj
      linarith only [hj]
    · change 1 ≤ Real.cos θ * (w 0 0 - w 1 0) + Real.sin θ * (w 0 1 - w 1 1) at hj
      linarith only [hj, hθ]
    · change 1 ≤ Real.cos θ * (w 1 0 - w 0 0) + Real.sin θ * (w 1 1 - w 0 1) at hj
      linarith only [hj, hθ]
    · simp only [sub_self, mul_zero, add_zero] at hj
      linarith only [hj]

#print axioms m01_zero_width_bellman_ok

end BellmanForestEscapeDag.ZeroAndOneSegmentZeroWidthEliminator
