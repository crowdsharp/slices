import JacobsthalFormal.ZetaFullContourShiftV224

/-! Explicit pointwise majorants on the actual shifted Perron contour. -/
set_option autoImplicit false
namespace JacobsthalFormal
open Set
noncomputable section

private theorem contourLog_nonneg (t : ℝ) :
    0 ≤ Real.log (2*(1+3*(|t|+3)*(|t|+4))) := by
  apply Real.log_nonneg
  nlinarith [abs_nonneg t, sq_nonneg (|t|)]

private theorem contourLog_mono_abs {u t : ℝ} (h : |u| ≤ |t|) :
    Real.log (2*(1+3*(|u|+3)*(|u|+4))) ≤
      Real.log (2*(1+3*(|t|+3)*(|t|+4))) := by
  apply Real.log_le_log (by positivity)
  have := mul_le_mul (show |u|+3 ≤ |t|+3 by linarith)
    (show |u|+4 ≤ |t|+4 by linarith) (by positivity : 0 ≤ |u|+4)
    (by positivity : 0 ≤ |t|+3)
  linarith

theorem zetaContourBound_nonneg (t : ℝ) : 0 ≤ zetaContourBound t := by
  have hA := zetaLocalErrorBudget_ge_one t
  have hL := contourLog_nonneg t
  have hd : 0 < Real.log (6/5 : ℝ) := Real.log_pos (by norm_num)
  unfold zetaContourBound
  positivity

theorem zetaContourBound_mono_abs {u t : ℝ} (h : |u| ≤ |t|) :
    zetaContourBound u ≤ zetaContourBound t := by
  have hd : 0 < Real.log (6/5 : ℝ) := Real.log_pos (by norm_num)
  have hL := contourLog_mono_abs h
  have hA := zetaLocalErrorBudget_mono_abs h
  unfold zetaContourBound
  exact add_le_add (mul_le_mul (by linarith)
    (div_le_div_of_nonneg_right hL hd.le)
    (div_nonneg (contourLog_nonneg u) hd.le)
    (by have := zetaLocalErrorBudget_ge_one t; linarith))
    (mul_le_mul_of_nonneg_left hL (by norm_num))

theorem zetaContourLeft_ge_half (T : ℝ) : 1/2 ≤ zetaContourLeft T := by
  have := zetaZeroFreeWidth_le T
  unfold zetaContourLeft
  linarith

/-- A quadratic denominator bound valid to the left of one. -/
theorem perronVertical_denominator_norm_lower_half {a : ℝ} (ha : 1/2 ≤ a) (t : ℝ) :
    (1+t^2)/4 ≤ ‖perronVertical a t*(perronVertical a t+1)‖ := by
  have hsq : ‖perronVertical a t‖^2 = a^2+t^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [pow_two]
  have hsq' : ‖perronVertical a t+1‖^2 = (a+1)^2+t^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [pow_two]
  have hn : ‖perronVertical a t‖ ≤ ‖perronVertical a t+1‖ := by
    nlinarith [norm_nonneg (perronVertical a t), norm_nonneg (perronVertical a t+1)]
  rw [norm_mul]
  have hm := mul_le_mul_of_nonneg_left hn (norm_nonneg (perronVertical a t))
  nlinarith [sq_nonneg t, sq_nonneg (a-1/2)]

theorem perronVertical_denominator_norm_lower_height (r t : ℝ) :
    t^2 ≤ ‖perronVertical r t*(perronVertical r t+1)‖ := by
  have h1 : |t| ≤ ‖perronVertical r t‖ := by
    simpa using Complex.abs_im_le_norm (perronVertical r t)
  have h2 : |t| ≤ ‖perronVertical r t+1‖ := by
    simpa using Complex.abs_im_le_norm (perronVertical r t+1)
  rw [norm_mul]
  simpa only [← pow_two, sq_abs] using mul_le_mul h1 h2 (abs_nonneg t) (norm_nonneg _)

/-- The multiplier's numerator norm is exactly the real power. -/
theorem perronComplexMultiplier_exp_norm {x : ℝ} (hx : 0 < x) (r t : ℝ) :
    ‖Complex.exp (perronVertical r t*(Real.log x : ℂ))‖ = x^r := by
  rw [Complex.norm_exp, Real.rpow_def_of_pos hx]
  simp [Complex.mul_re, mul_comm]

theorem perronComplexMultiplier_norm_bound_half {x a : ℝ}
    (hx : 0 < x) (ha : 1/2 ≤ a) (t : ℝ) :
    ‖perronComplexMultiplier x (perronVertical a t)‖ ≤ 4*x^a*(1+t^2)⁻¹ := by
  rw [perronComplexMultiplier, norm_div, perronComplexMultiplier_exp_norm hx]
  calc
    _ ≤ x^a/((1+t^2)/4) := div_le_div_of_nonneg_left
      (Real.rpow_nonneg hx.le _) (by positivity) (perronVertical_denominator_norm_lower_half ha t)
    _ = _ := by field_simp <;> ring

theorem perronComplexMultiplier_norm_bound_height {x σ r t : ℝ}
    (hx : 1 ≤ x) (hr : r ≤ σ) (ht : t ≠ 0) :
    ‖perronComplexMultiplier x (perronVertical r t)‖ ≤ x^σ/t^2 := by
  have hx0 : 0 < x := by linarith
  rw [perronComplexMultiplier, norm_div, perronComplexMultiplier_exp_norm hx0]
  calc
    _ ≤ x^r/t^2 := div_le_div_of_nonneg_left (Real.rpow_nonneg hx0.le _) (sq_pos_of_ne_zero ht)
      (perronVertical_denominator_norm_lower_height r t)
    _ ≤ _ := div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hx hr) (sq_nonneg t)

/-- Distance from the pole along the shifted vertical side. -/
theorem zetaContourLeft_pole_distance (T t : ℝ) :
    zetaZeroFreeWidth T/4 ≤ ‖perronVertical (zetaContourLeft T) t-1‖ := by
  have h := Complex.abs_re_le_norm (perronVertical (zetaContourLeft T) t-1)
  simp only [Complex.sub_re, perronVertical_re, Complex.one_re] at h
  rw [abs_of_nonpos (by have := zetaContourLeft_lt_one T; linarith)] at h
  unfold zetaContourLeft at h ⊢
  linarith

theorem zetaNegativeLogDerivative_left_bound {T t : ℝ} (ht : |t| ≤ |T|) :
    ‖zetaNegativeLogDerivative (perronVertical (zetaContourLeft T) t)‖ ≤
      4000*zetaLocalErrorBudget T+zetaContourBound T := by
  have hw := zetaZeroFreeWidth_pos T
  have hdist := zetaContourLeft_pole_distance T t
  have hne : perronVertical (zetaContourLeft T) t ≠ 1 := by
    intro h
    rw [h, sub_self, norm_zero] at hdist
    linarith
  have hs : 1-zetaZeroFreeWidth t/4 ≤ zetaContourLeft T := by
    have := zetaZeroFreeWidth_antitone_abs ht
    unfold zetaContourLeft
    linarith
  have hb := zetaNegativeLogDerivative_contour_bound hne (by simpa using hs)
    (by simp only [perronVertical_re]; have := zetaContourLeft_lt_one T; linarith)
  simp only [perronVertical_im] at hb
  have hi := one_div_le_one_div_of_le (show 0 < zetaZeroFreeWidth T/4 by positivity) hdist
  have he : 1/(zetaZeroFreeWidth T/4) = 4000*zetaLocalErrorBudget T := by
    have hn : zetaLocalErrorBudget T ≠ 0 := by have := zetaLocalErrorBudget_ge_one T; linarith
    unfold zetaZeroFreeWidth
    field_simp; ring
  rw [he] at hi
  exact hb.trans (add_le_add hi (zetaContourBound_mono_abs ht))

theorem zetaNegativeLogDerivative_horizontal_bound {σ T r t : ℝ}
    (hσ : σ ≤ 2) (hT : 0 < T) (hr : r ∈ Icc (zetaContourLeft T) σ)
    (ht : |t| = T) :
    ‖zetaNegativeLogDerivative (perronVertical r t)‖ ≤ 1/T+zetaContourBound T := by
  have hd : T ≤ ‖perronVertical r t-1‖ := by
    have := Complex.abs_im_le_norm (perronVertical r t-1)
    simpa [ht] using this
  have hne : perronVertical r t ≠ 1 := by
    intro h
    rw [h, sub_self, norm_zero] at hd
    linarith
  have hstrip : 1-zetaZeroFreeWidth t/4 ≤ r := by
    have hw := zetaZeroFreeWidth_antitone_abs (show |t| ≤ |T| by rw [ht, abs_of_pos hT])
    have hh := hr.1
    unfold zetaContourLeft at hh
    linarith
  have hb := zetaNegativeLogDerivative_contour_bound hne (by simpa using hstrip)
    (by simpa using hr.2.trans hσ)
  simp only [perronVertical_im] at hb
  exact hb.trans (add_le_add (one_div_le_one_div_of_le hT hd)
    (zetaContourBound_mono_abs (by rw [ht, abs_of_pos hT])))

theorem zetaPerronFunction_left_majorant {x T t : ℝ}
    (hx : 0 < x) (ht : |t| ≤ |T|) :
    ‖zetaPerronFunction x (perronVertical (zetaContourLeft T) t)‖ ≤
      (4*x^(zetaContourLeft T)*(4000*zetaLocalErrorBudget T+zetaContourBound T))*(1+t^2)⁻¹ := by
  rw [zetaPerronFunction, norm_mul]
  have h := mul_le_mul (zetaNegativeLogDerivative_left_bound ht)
    (perronComplexMultiplier_norm_bound_half hx (zetaContourLeft_ge_half T) t)
    (norm_nonneg _) (by have := zetaLocalErrorBudget_ge_one T; have := zetaContourBound_nonneg T; positivity)
  exact h.trans_eq (by ring)

theorem zetaPerronFunction_horizontal_majorant {x σ T r t : ℝ}
    (hx : 1 ≤ x) (hσ : σ ≤ 2) (hT : 0 < T)
    (hr : r ∈ Icc (zetaContourLeft T) σ) (ht : |t| = T) :
    ‖zetaPerronFunction x (perronVertical r t)‖ ≤ x^σ*(1/T+zetaContourBound T)/T^2 := by
  have ht0 : t ≠ 0 := by intro h; simp [h] at ht; linarith
  have ht2 : t^2 = T^2 := by nlinarith [sq_abs t]
  rw [zetaPerronFunction, norm_mul]
  have h := mul_le_mul (zetaNegativeLogDerivative_horizontal_bound hσ hT hr ht)
    (perronComplexMultiplier_norm_bound_height hx hr.2 ht0)
    (norm_nonneg _) (by have := zetaContourBound_nonneg T; positivity)
  rw [ht2] at h
  exact h.trans_eq (by ring)

end
end JacobsthalFormal
