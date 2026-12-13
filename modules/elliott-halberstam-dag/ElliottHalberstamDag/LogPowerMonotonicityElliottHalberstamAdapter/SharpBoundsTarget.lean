import ElliottHalberstamDag.Specs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped Classical

namespace ElliottHalberstamDag.LogPowerMonotonicityElliottHalberstamAdapter

open ElliottHalberstamDag.Specs

theorem log_power_mono_eh_ok : ElliottHalberstamDag.Specs.LogPowerMonotonicityElliottHalberstamAdapterSpec := by
  intro ε A₁ A₂ _ _ _ hA ⟨C, hC, h⟩
  refine ⟨C, hC, fun N hN => ?_⟩
  obtain ⟨E, hE, hsum⟩ := h N hN
  have hNreal : (10 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := lt_of_lt_of_le (by norm_num) hNreal
  have hlog : 1 ≤ Real.log (N : ℝ) :=
    ((Real.le_log_iff_exp_le hN0).mpr (Real.exp_one_lt_three.le.trans ((by norm_num : (3 : ℝ) ≤ 10).trans hNreal)))
  have hmono := Real.rpow_le_rpow_of_exponent_le hlog hA
  exact ⟨E, hE, hsum.trans (div_le_div_of_nonneg_left (mul_nonneg hC.le hN0.le)
    (Real.rpow_pos_of_pos (by linarith) _) hmono)⟩

end ElliottHalberstamDag.LogPowerMonotonicityElliottHalberstamAdapter
