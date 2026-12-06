import JacobsthalFormal.ZetaZeroFreeScaleV224

/-! An explicit zero-free strip for the actual zeta function at every height.
The constants are deliberately coarse; every analytic input is proved. -/
set_option autoImplicit false
namespace JacobsthalFormal
noncomputable section

def zetaZeroFreeWidth (t : ℝ) : ℝ := 1/(1000*zetaLocalErrorBudget t)

theorem zetaZeroFreeWidth_pos (t : ℝ) : 0 < zetaZeroFreeWidth t := by
  have h : 0 < zetaLocalErrorBudget t := lt_of_lt_of_le zero_lt_one
    (zetaLocalErrorBudget_ge_one t)
  unfold zetaZeroFreeWidth
  positivity

theorem zetaZeroFreeWidth_le (t : ℝ) : zetaZeroFreeWidth t ≤ 1/1000 := by
  have h := zetaLocalErrorBudget_ge_one t
  unfold zetaZeroFreeWidth
  apply (div_le_iff₀ (by linarith : 0 < 1000*zetaLocalErrorBudget t)).mpr
  linarith

/-- The 3,4,1 positivity inequality excludes every zero in the stated strip
at heights at least 1/8 in absolute value. -/
theorem zeta_ne_zero_explicit_strip_high {β t : ℝ}
    (ht : (1/8:ℝ) ≤ |t|) (hstrip : 1-zetaZeroFreeWidth t ≤ β)
    (ha : (β:ℂ)+Complex.I*t ≠ 1) : riemannZeta ((β:ℂ)+Complex.I*t) ≠ 0 := by
  intro hz
  let A : ℝ := zetaLocalErrorBudget t
  have hA : 1 ≤ A := zetaLocalErrorBudget_ge_one t
  have hApos : 0 < A := by linarith
  let d : ℝ := 1/(100*A)
  have hd : 0 < d := by dsimp [d]; positivity
  have hdle : d ≤ 1/100 := by
    dsimp [d]
    apply (div_le_iff₀ (by positivity : 0 < 100*A)).mpr
    linarith
  have hdmul : d*(100*A) = 1 := div_mul_cancel₀ _ (by positivity)
  have hwidth : zetaZeroFreeWidth t = d/10 := by
    dsimp [zetaZeroFreeWidth,d,A]
    ring
  have hβ1 : β ≤ 1 := by simpa using zetaZero_re_le_one hz
  have hβ34 : 3/4 ≤ β := by
    have hw := zetaZeroFreeWidth_le t
    linarith
  have hσ : 1 < 1+d := by linarith
  have hσ2 : 1+d ≤ 2 := by linarith
  have hzero := zetaNegativeLogDerivative_re_budget hσ hσ2 0
  simp only [Complex.ofReal_zero, mul_zero, add_zero] at hzero
  have hp0 : (1/(((1+d:ℝ):ℂ)-1)).re = 1/d := by
    have he : ((1+d:ℝ):ℂ)-1 = (d:ℂ) := by push_cast; ring
    rw [he]
    norm_cast
  rw [hp0] at hzero
  have hA0 : zetaLocalErrorBudget 0 ≤ A := zetaLocalErrorBudget_zero_le t
  have hA2 : zetaLocalErrorBudget (2*t) ≤ 2*A := zetaLocalErrorBudget_double_le t
  have hone := zetaNegativeLogDerivative_re_budget_of_zero hσ hσ2 hβ34 ha hz
  have htwo := zetaNegativeLogDerivative_re_budget hσ hσ2 (2*t)
  have hp1 := zetaPoleTerm_re_le_eight
    (s := ((1+d:ℝ):ℂ)+Complex.I*t) (by simpa using ht)
  have ht2 : (1/8:ℝ) ≤ |2*t| := by rw [abs_mul]; norm_num; linarith
  have hp2 := zetaPoleTerm_re_le_eight
    (s := ((1+d:ℝ):ℂ)+Complex.I*(2*t)) (by simpa using ht2)
  have hpos := zetaNegativeLogDerivative_three_four_one hσ t
  push_cast at hzero hone htwo hp1 hp2 hpos
  have hcombined : 0 ≤ 3*(1/d) - 4*(1/(1+d-β)) + 40 + 9*A := by
    change _ ≤ _-1/(1+d-β)+A at hone
    linarith only [hzero, hA0, hone, htwo, hp1, hp2, hpos, hA2]
  have hden : 0 < 1+d-β := by linarith
  have hclose : 1+d-β ≤ 11*d/10 := by rw [hwidth] at hstrip; linarith
  have hrec : 1000*A/11 ≤ 1/(1+d-β) := by
    apply (le_div_iff₀ hden).mpr
    have hm := mul_le_mul_of_nonneg_left hclose
      (by positivity : 0 ≤ 1000*A/11)
    nlinarith only [hm, hdmul]
  have hinv : 1/d = 100*A := (div_eq_iff (ne_of_gt hd)).mpr (by nlinarith [hdmul])
  rw [hinv] at hcombined
  linarith only [hA, hcombined, hrec]

/-- At every real height, zeta is nonzero on and to the right of the explicit
logarithmic boundary. The original pole is excluded from the statement. -/
theorem zeta_ne_zero_explicit_strip {s : ℂ} (hs : s ≠ 1)
    (hstrip : 1-zetaZeroFreeWidth s.im ≤ s.re) : riemannZeta s ≠ 0 := by
  by_cases hr : 1 < s.re
  · exact riemannZeta_ne_zero_of_one_lt_re hr
  have hre : s.re ≤ 1 := le_of_not_gt hr
  by_cases ht : (1/8:ℝ) ≤ |s.im|
  · have he : (s.re:ℂ)+Complex.I*s.im = s := by apply Complex.ext <;> simp
    have h := zeta_ne_zero_explicit_strip_high ht hstrip (by simpa only [he] using hs)
    simpa only [he] using h
  · apply zeta_ne_zero_near_one _ hs
    have h := Complex.norm_le_abs_re_add_abs_im (s-1)
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im,
      sub_zero, abs_of_nonpos (sub_nonpos.mpr hre)] at h
    have hw := zetaZeroFreeWidth_le s.im
    change ‖s-1‖ ≤ _ at h
    linarith

/-- Every actual zero off the pole lies strictly left of the explicit boundary. -/
theorem zetaZero_re_lt_strip_boundary {s : ℂ} (hs : s ≠ 1) (hz : riemannZeta s = 0) :
    s.re < 1-zetaZeroFreeWidth s.im := by
  exact lt_of_not_ge (fun h => zeta_ne_zero_explicit_strip hs h hz)

/-- The entire pole-removed zeta function has no zeros in this closed strip,
including the point s=1 itself. -/
theorem zetaPoleRemoved_ne_zero_explicit_strip {s : ℂ}
    (hstrip : 1-zetaZeroFreeWidth s.im ≤ s.re) : zetaPoleRemoved s ≠ 0 := by
  intro h
  have hz := (zetaPoleRemoved_zero_iff s).mp h
  exact zeta_ne_zero_explicit_strip hz.1 hstrip hz.2

end
end JacobsthalFormal
