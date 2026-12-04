import JacobsthalFormal.ZetaContourMajorantsV224

/-! Numerical bounds for both remaining contour terms and for the actual
finite smoothed Mangoldt sum. No contour estimate is supplied as a premise. -/
set_option autoImplicit false
namespace JacobsthalFormal
open MeasureTheory Set
open scoped Interval
noncomputable section

/-- The finite vertical segment is bounded by the full quadratic mass pi. -/
theorem perronFiniteIntegral_norm_of_quadratic_bound {f : ℝ → ℂ} {C T : ℝ}
    (hC : 0 ≤ C) (hT : 0 ≤ T)
    (hb : ∀ t ∈ Icc (-T) T, ‖f t‖ ≤ C*(1+t^2)⁻¹) :
    ‖∫ t in -T..T, f t‖ ≤ C*Real.pi := by
  have hTT : -T ≤ T := by linarith
  have h := intervalIntegral.norm_integral_le_of_norm_le
    (f := f) (a := -T) (b := T) (g := fun t : ℝ => C*(1+t^2)⁻¹)
    (by
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
      rw [uIoc_of_le hTT] at ht
      exact hb t ⟨ht.1.le, ht.2⟩)
    ((integrable_inv_one_add_sq.const_mul C).intervalIntegrable)
  rw [intervalIntegral.integral_const_mul, integral_inv_one_add_sq, Real.arctan_neg] at h
  have ha : 0 ≤ Real.arctan T := by
    simpa using Real.arctan_strictMono.monotone hT
  rw [abs_of_nonneg (mul_nonneg hC (by linarith))] at h
  exact h.trans (mul_le_mul_of_nonneg_left (by linarith [Real.arctan_lt_pi_div_two T]) hC)

/-- An explicit bound on the actual normalized shifted vertical integral. -/
theorem zetaSmoothedPerronTruncated_left_bound {x T : ℝ}
    (hx : 0 < x) (hT : 0 ≤ T) :
    ‖zetaSmoothedPerronTruncated (zetaContourLeft T) x T‖ ≤
      2*x^(zetaContourLeft T)*(4000*zetaLocalErrorBudget T+zetaContourBound T) := by
  have hC : 0 ≤ 4*x^(zetaContourLeft T)*(4000*zetaLocalErrorBudget T+zetaContourBound T) := by
    have := zetaContourBound_nonneg T
    have := zetaLocalErrorBudget_ge_one T
    have := Real.rpow_nonneg hx.le (zetaContourLeft T)
    positivity
  have hb := perronFiniteIntegral_norm_of_quadratic_bound hC hT
    (fun t ht => zetaPerronFunction_left_majorant hx
      ((abs_le.mpr ht).trans (le_abs_self T)))
  unfold zetaSmoothedPerronTruncated
  simp_rw [← zetaPerronFunction_vertical]
  rw [norm_mul]
  have hn : ‖((2*Real.pi : ℝ)⁻¹ : ℂ)‖ = (2*Real.pi)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [hn]
  calc
    _ ≤ (2*Real.pi)⁻¹*((4*x^(zetaContourLeft T)*
        (4000*zetaLocalErrorBudget T+zetaContourBound T))*Real.pi) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by field_simp; ring

/-- The length of a horizontal side times its explicit uniform majorant. -/
theorem zetaPerronFunction_horizontal_integral_bound {x σ T t : ℝ}
    (hx : 1 ≤ x) (hσ : 1 < σ) (hσ2 : σ ≤ 2) (hT : 0 < T) (ht : |t| = T) :
    ‖∫ r in zetaContourLeft T..σ, zetaPerronFunction x (perronVertical r t)‖ ≤
      (σ-zetaContourLeft T)*x^σ*(1/T+zetaContourBound T)/T^2 := by
  have hab : zetaContourLeft T ≤ σ := (zetaContourLeft_lt_one T).le.trans hσ.le
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := zetaContourLeft T) (b := σ)
    (f := fun r => zetaPerronFunction x (perronVertical r t))
    (C := x^σ*(1/T+zetaContourBound T)/T^2) (by
      intro r hr
      rw [uIoc_of_le hab] at hr
      exact zetaPerronFunction_horizontal_majorant hx hσ2 hT ⟨hr.1.le, hr.2⟩ ht)
  rw [abs_of_nonneg (sub_nonneg.mpr hab)] at h
  exact h.trans_eq (by ring)

/-- Both horizontal sides are included, with the Perron normalization. -/
theorem zetaPerronHorizontalCorrection_norm_bound {x σ T : ℝ}
    (hx : 1 ≤ x) (hσ : 1 < σ) (hσ2 : σ ≤ 2) (hT : 0 < T) :
    ‖zetaPerronHorizontalCorrection σ x T‖ ≤
      (σ-zetaContourLeft T)*x^σ*(1/T+zetaContourBound T)/(Real.pi*T^2) := by
  have hb := zetaPerronFunction_horizontal_integral_bound hx hσ hσ2 hT
    (show |-T| = T by rw [abs_neg, abs_of_pos hT])
  have ht := zetaPerronFunction_horizontal_integral_bound hx hσ hσ2 hT (abs_of_pos hT)
  unfold zetaPerronHorizontalCorrection
  rw [norm_mul]
  have hn : ‖Complex.I/(2*(Real.pi : ℂ))‖ = (2*Real.pi)⁻¹ := by
    rw [norm_div, Complex.norm_I, norm_mul]
    norm_num [Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, one_div]
  rw [hn]
  have hsub := norm_sub_le
    (∫ r in zetaContourLeft T..σ, zetaPerronFunction x (perronVertical r (-T)))
    (∫ r in zetaContourLeft T..σ, zetaPerronFunction x (perronVertical r T))
  calc
    _ ≤ (2*Real.pi)⁻¹*(2*((σ-zetaContourLeft T)*x^σ*(1/T+zetaContourBound T)/T^2)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by field_simp; ring

/-- A fully explicit error budget with free finite-height contour parameters. -/
def smoothedMangoldtContourError (σ x T : ℝ) : ℝ :=
  2*x^(zetaContourLeft T)*(4000*zetaLocalErrorBudget T+zetaContourBound T) +
    (σ-zetaContourLeft T)*x^σ*(1/T+zetaContourBound T)/(Real.pi*T^2) +
      (2*(σ+1)*x^σ)/((σ-1)^2*Real.pi*T)

/-- All contour terms in the smoothed prime-sum error now have numerical bounds. -/
theorem smoothedMangoldtSum_explicit_contour_error {x σ T : ℝ}
    (hx : 1 ≤ x) (hσ : 1 < σ) (hσ2 : σ ≤ 2) (hT : 0 < T) :
    ‖(smoothedMangoldtSum x : ℂ)-(x : ℂ)/2‖ ≤ smoothedMangoldtContourError σ x T := by
  have hx0 : 0 < x := by linarith
  exact (smoothedMangoldtSum_contour_error_bound hx0 hσ hT).trans
    (add_le_add_right (add_le_add (zetaSmoothedPerronTruncated_left_bound hx0 hT.le)
      (zetaPerronHorizontalCorrection_norm_bound hx hσ hσ2 hT)) _)

/-- Real-valued arithmetic form of the complete numerical contour estimate. -/
theorem smoothedMangoldtSum_abs_error {x σ T : ℝ}
    (hx : 1 ≤ x) (hσ : 1 < σ) (hσ2 : σ ≤ 2) (hT : 0 < T) :
    |smoothedMangoldtSum x-x/2| ≤ smoothedMangoldtContourError σ x T := by
  have h := smoothedMangoldtSum_explicit_contour_error hx hσ hσ2 hT
  have he : (smoothedMangoldtSum x : ℂ)-(x : ℂ)/2 = ((smoothedMangoldtSum x-x/2 : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [he, Complex.norm_real, Real.norm_eq_abs] at h
  exact h

end
end JacobsthalFormal
