import ManinCubicSurfaceDag.Specs
import Mathlib.Tactic.Linarith

open scoped Classical

namespace ManinCubicSurfaceDag.TwoPlusEpsilonManinCubicEliminator


theorem two_plus_eps_manin_ok : ManinCubicSurfaceDag.Specs.TwoPlusEpsilonManinCubicEliminatorSpec := by
  intro hbox ε hε B hB
  have hb : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast (show 1 ≤ B by omega)
  have hexp := Real.rpow_le_rpow_of_exponent_le hb (show (3 : ℝ) ≤ 1 + ε by linarith only [hε])
  have hcast : (3 : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
  rw [hcast, Real.rpow_natCast] at hexp
  exact (hbox B hB).trans (mul_le_mul_of_nonneg_left hexp (by norm_num))

end ManinCubicSurfaceDag.TwoPlusEpsilonManinCubicEliminator
