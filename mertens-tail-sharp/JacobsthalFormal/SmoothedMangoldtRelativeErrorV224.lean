import JacobsthalFormal.ZetaContourIntegralBoundsV224

/-! Choosing the right Perron abscissa gives a numerical relative error with
only the contour height left free. The exponentially small left-side factor
is displayed explicitly; no asymptotic rate is assumed. -/
set_option autoImplicit false
namespace JacobsthalFormal
noncomputable section

def smoothedPerronAbscissa (x : ℝ) : ℝ := 1+(Real.log x)⁻¹

theorem smoothedPerronAbscissa_range {x : ℝ} (hx : Real.exp 1 ≤ x) :
    1 < smoothedPerronAbscissa x ∧ smoothedPerronAbscissa x ≤ 2 := by
  have hl : 1 ≤ Real.log x := by
    simpa using Real.log_le_log (Real.exp_pos 1) hx
  have hl0 : 0 < Real.log x := by linarith
  have hi : (Real.log x)⁻¹ ≤ 1 := (inv_le_one₀ hl0).mpr hl
  have hip := inv_pos.mpr hl0
  unfold smoothedPerronAbscissa
  constructor <;> linarith

theorem rpow_smoothedPerronAbscissa {x : ℝ} (hx : Real.exp 1 ≤ x) :
    x^(smoothedPerronAbscissa x) = x*Real.exp 1 := by
  have hx0 : 0 < x := (Real.exp_pos 1).trans_le hx
  have hl : 1 ≤ Real.log x := by
    simpa using Real.log_le_log (Real.exp_pos 1) hx
  have hln : Real.log x ≠ 0 := by linarith
  rw [smoothedPerronAbscissa, Real.rpow_add hx0, Real.rpow_one,
    Real.rpow_def_of_pos hx0, mul_inv_cancel₀ hln]

theorem rpow_zetaContourLeft {x : ℝ} (hx : 0 < x) (T : ℝ) :
    x^(zetaContourLeft T) = x*Real.exp (-Real.log x/(4000*zetaLocalErrorBudget T)) := by
  rw [Real.rpow_def_of_pos hx]
  conv_rhs => rw [← Real.exp_log hx, ← Real.exp_add]
  simp only [Real.log_exp]
  congr 1
  unfold zetaContourLeft zetaZeroFreeWidth
  ring

/-- The error after choosing sigma=1+1/log x. The height T is still free. -/
def smoothedMangoldtRelativeError (x T : ℝ) : ℝ :=
  2*Real.exp (-Real.log x/(4000*zetaLocalErrorBudget T))*
      (4000*zetaLocalErrorBudget T+zetaContourBound T) +
    2*Real.exp 1*(1/T+zetaContourBound T)/(Real.pi*T^2) +
      6*Real.exp 1*(Real.log x)^2/(Real.pi*T)

/-- The fully explicit contour error is bounded at a concrete right abscissa. -/
theorem smoothedMangoldtContourError_chosen_abscissa {x T : ℝ}
    (hx : Real.exp 1 ≤ x) (hT : 0 < T) :
    smoothedMangoldtContourError (smoothedPerronAbscissa x) x T ≤
      x*smoothedMangoldtRelativeError x T := by
  have hx0 : 0 < x := (Real.exp_pos 1).trans_le hx
  have hs := smoothedPerronAbscissa_range hx
  have hB : 0 ≤ 1/T+zetaContourBound T := by
    have := zetaContourBound_nonneg T
    positivity
  have hpow : 0 ≤ x^(smoothedPerronAbscissa x) := Real.rpow_nonneg hx0.le _
  have hwidth : smoothedPerronAbscissa x-zetaContourLeft T ≤ 2 := by
    have := zetaContourLeft_pos T
    linarith [hs.2]
  have hhorizontal :
      (smoothedPerronAbscissa x-zetaContourLeft T)*x^(smoothedPerronAbscissa x)*
        (1/T+zetaContourBound T)/(Real.pi*T^2) ≤
      x*(2*Real.exp 1*(1/T+zetaContourBound T)/(Real.pi*T^2)) := by
    have h := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hwidth hpow) hB)
      (show 0 ≤ Real.pi*T^2 by positivity)
    exact h.trans_eq (by rw [rpow_smoothedPerronAbscissa hx]; ring)
  have hl : 1 ≤ Real.log x := by
    simpa using Real.log_le_log (Real.exp_pos 1) hx
  have hln : Real.log x ≠ 0 := by linarith
  have htrunceq : (2*(smoothedPerronAbscissa x+1)*x^(smoothedPerronAbscissa x))/
      ((smoothedPerronAbscissa x-1)^2*Real.pi*T) =
      2*(smoothedPerronAbscissa x+1)*x^(smoothedPerronAbscissa x)*(Real.log x)^2/(Real.pi*T) := by
    unfold smoothedPerronAbscissa
    field_simp [hln] <;> ring
  have htrunc : (2*(smoothedPerronAbscissa x+1)*x^(smoothedPerronAbscissa x))/
      ((smoothedPerronAbscissa x-1)^2*Real.pi*T) ≤
      x*(6*Real.exp 1*(Real.log x)^2/(Real.pi*T)) := by
    rw [htrunceq]
    have hnum : 2*(smoothedPerronAbscissa x+1) ≤ 6 := by linarith [hs.2]
    have h := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hnum hpow) (sq_nonneg (Real.log x)))
      (show 0 ≤ Real.pi*T by positivity)
    exact h.trans_eq (by rw [rpow_smoothedPerronAbscissa hx]; ring)
  have hleft : 2*x^(zetaContourLeft T)*(4000*zetaLocalErrorBudget T+zetaContourBound T) =
      x*(2*Real.exp (-Real.log x/(4000*zetaLocalErrorBudget T))*
        (4000*zetaLocalErrorBudget T+zetaContourBound T)) := by
    rw [rpow_zetaContourLeft hx0]
    ring
  unfold smoothedMangoldtContourError smoothedMangoldtRelativeError
  rw [hleft]
  nlinarith

/-- An unconditional numerical relative estimate for the finite arithmetic sum. -/
theorem smoothedMangoldtSum_relative_error {x T : ℝ}
    (hx : Real.exp 1 ≤ x) (hT : 0 < T) :
    |smoothedMangoldtSum x/x-1/2| ≤ smoothedMangoldtRelativeError x T := by
  have hx0 : 0 < x := (Real.exp_pos 1).trans_le hx
  have hx1 : 1 ≤ x := (Real.one_le_exp (by norm_num : (0:ℝ) ≤ 1)).trans hx
  have hs := smoothedPerronAbscissa_range hx
  have hb := (smoothedMangoldtSum_abs_error hx1 hs.1 hs.2 hT).trans
    (smoothedMangoldtContourError_chosen_abscissa hx hT)
  have he : smoothedMangoldtSum x/x-1/2 = (smoothedMangoldtSum x-x/2)/x := by
    apply (eq_div_iff (ne_of_gt hx0)).mpr
    rw [sub_mul, div_mul_cancel₀ _ (ne_of_gt hx0)]
    ring
  rw [he, abs_div, abs_of_pos hx0]
  exact (div_le_iff₀ hx0).mpr (by simpa only [mul_comm] using hb)

end
end JacobsthalFormal
