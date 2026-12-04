import Pass54EnergyIdentity

namespace TwinBrunSieve.Certificate54
open Set MeasureTheory
open Certificate48 Certificate49 Certificate50 Certificate51 Certificate53

theorem windowSpectrum_abs_le {ell : ℝ} (hell : 0 ≤ ell) (v : ℝ) :
    |windowSpectrum ell v| ≤ ell := by
  by_cases hv : v = 0
  · simp [hv,windowSpectrum_zero,abs_of_nonneg hell]
  · rw [windowSpectrum_of_ne ell hv,abs_div]
    calc
      _ ≤ |Real.pi*ell*v|/|Real.pi*v| :=
        div_le_div_of_nonneg_right Real.abs_sin_le_abs (abs_nonneg _)
      _ = ell := by
        rw [show Real.pi*ell*v = ell*(Real.pi*v) by ring,abs_mul,abs_of_nonneg hell]
        exact mul_div_cancel_right₀ ell (abs_ne_zero.mpr (mul_ne_zero Real.pi_ne_zero hv))

theorem polynomial_energy_integral (ell : ℝ) :
    (∫ v in (0 : ℝ)..1, (ell+1-v)^2) = ell^2+ell+1/3 := by
  have hd (v : ℝ) : HasDerivAt
      (fun u : ℝ => (ell+1)^2*u-(ell+1)*u^2+u^3/3) ((ell+1-v)^2) v := by
    convert ((((hasDerivAt_id v).const_mul ((ell+1)^2)).sub
      (((hasDerivAt_id v).pow 2).const_mul (ell+1))).add
      (((hasDerivAt_id v).pow 3).div_const 3)) using 1 <;> dsimp only [id_eq] <;> ring
  have hc : Continuous (fun v : ℝ => (ell+1-v)^2) := by fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hd v)
    (hc.intervalIntegrable (μ := volume) 0 1)
  rw [h]
  ring

end TwinBrunSieve.Certificate54
