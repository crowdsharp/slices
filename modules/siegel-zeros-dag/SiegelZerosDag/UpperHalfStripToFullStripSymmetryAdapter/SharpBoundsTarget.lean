import SiegelZerosDag.Specs
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped Classical

namespace SiegelZerosDag.UpperHalfStripToFullStripSymmetryAdapter


theorem right_half_to_full_strip_grh_ok : SiegelZerosDag.Specs.UpperHalfStripToFullStripSymmetryAdapterSpec := by
  intro tail d _ ψ s hd hψ hs0 hs1 hz
  by_cases hhigh : (1 / 2 : ℝ) < s.re
  · exact (tail d ψ s hd hψ hhigh hs1 hz).elim
  by_cases hline : s.re = (1 / 2 : ℝ)
  · exact hline
  have hl : s.re < (1 / 2 : ℝ) := lt_of_le_of_ne (le_of_not_gt hhigh) hline
  have hsr : (1 - s).re = 1 - s.re := by simp
  have hne : s ≠ 0 := by intro he; subst s; simp at hs0
  have hg : DirichletCharacter.gammaFactor ψ s ≠ 0 := by
    unfold DirichletCharacter.gammaFactor
    split_ifs
    · exact Complex.Gammaℝ_ne_zero_of_re_pos hs0
    · exact Complex.Gammaℝ_ne_zero_of_re_pos (by simp only [Complex.add_re, Complex.one_re]; linarith)
  rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor ψ s (Or.inl hne),
    div_eq_zero_iff] at hz
  have hc := hz.resolve_right hg
  have hFe := hψ.completedLFunction_one_sub (1 - s)
  rw [show (1 : ℂ) - (1 - s) = s by ring, hc] at hFe
  have hcast : (d : ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hpow : (d : ℂ) ^ ((1 - s) - 1 / 2) ≠ 0 := by
    simp [Complex.cpow_eq_zero_iff, hcast]
  have hroot : DirichletCharacter.rootNumber ψ ≠ 0 := DirichletCharacter.rootNumber_ne_zero hψ
  have hc' := (mul_eq_zero.mp hFe.symm).resolve_left (mul_ne_zero hpow hroot)
  have hne' : 1 - s ≠ 0 := by
    intro hz'
    have he := congrArg Complex.re hz'
    simp only [hsr, Complex.zero_re] at he
    linarith
  have hz' : DirichletCharacter.LFunction ψ⁻¹ (1 - s) = 0 := by
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor _ _ (Or.inl hne'), hc', zero_div]
  exact (tail d ψ⁻¹ (1 - s) hd hψ.inv (by linarith) (by linarith) hz').elim

end SiegelZerosDag.UpperHalfStripToFullStripSymmetryAdapter
