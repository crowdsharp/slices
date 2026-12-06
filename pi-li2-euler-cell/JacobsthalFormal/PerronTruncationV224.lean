import JacobsthalFormal.ZetaPerronInterchangeV224
import JacobsthalFormal.ZetaExplicitRightHalfPlaneV224

/-! Explicit finite-height errors for the absolutely convergent Perron integrals.
The infinite integral has not yet been evaluated by inversion or contour shifting. -/
set_option autoImplicit false
namespace JacobsthalFormal
open MeasureTheory Set
noncomputable section

private theorem arctan_le_nonneg_argument {y : ℝ} (hy : 0 ≤ y) : Real.arctan y ≤ y := by
  have h := intervalIntegral.integral_mono_on hy
    (integrable_inv_one_add_sq.intervalIntegrable : IntervalIntegrable
      (fun t : ℝ => (1+t^2)⁻¹) volume 0 y)
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 y)
    (fun t _ => (inv_le_one₀ (by positivity : (0 : ℝ) < 1+t^2)).mpr (by nlinarith))
  simpa using h

/-- A whole-line norm estimate for the common quadratic majorant. -/
theorem perronIntegral_norm_of_quadratic_bound {f : ℝ → ℂ} {C : ℝ}
    (hb : ∀ t, ‖f t‖ ≤ C*(1+t^2)⁻¹) :
    ‖∫ t : ℝ, f t‖ ≤ C * Real.pi := by
  have h := norm_integral_le_of_norm_le (integrable_inv_one_add_sq.const_mul C) (ae_of_all _ hb)
  simpa only [MeasureTheory.integral_const_mul, integral_univ_inv_one_add_sq] using h

/-- Both discarded tails are retained; the cutoff may be any real height. -/
theorem perronIntegral_truncation_arctan_bound {f : ℝ → ℂ} {C : ℝ}
    (hf : Integrable f) (hb : ∀ t, ‖f t‖ ≤ C*(1+t^2)⁻¹) (T : ℝ) :
    ‖(∫ t : ℝ, f t) - ∫ t in -T..T, f t‖ ≤ 2*C*(Real.pi/2-Real.arctan T) := by
  have hleft : ‖∫ t in Iic (-T), f t‖ ≤ C*(Real.pi/2-Real.arctan T) := by
    have h := norm_integral_le_of_norm_le
      ((integrable_inv_one_add_sq.const_mul C).integrableOn (s := Iic (-T))) (ae_of_all _ hb)
    simpa only [MeasureTheory.integral_const_mul, integral_Iic_inv_one_add_sq, Real.arctan_neg,
      neg_add_eq_sub] using h
  have hright : ‖∫ t in Ioi T, f t‖ ≤ C*(Real.pi/2-Real.arctan T) := by
    have h := norm_integral_le_of_norm_le
      ((integrable_inv_one_add_sq.const_mul C).integrableOn (s := Ioi T)) (ae_of_all _ hb)
    simpa only [MeasureTheory.integral_const_mul, integral_Ioi_inv_one_add_sq] using h
  have he : (∫ t : ℝ, f t) - ∫ t in -T..T, f t =
      (∫ t in Iic (-T), f t) + ∫ t in Ioi T, f t := by
    rw [← intervalIntegral.integral_Iic_add_Ioi
      (hf.integrableOn (s := Iic T)) (hf.integrableOn (s := Ioi T)),
      ← intervalIntegral.integral_Iic_sub_Iic
        (hf.integrableOn (s := Iic (-T))) (hf.integrableOn (s := Iic T))]
    abel
  rw [he]
  exact (norm_add_le _ _).trans (by linarith)

/-- An explicit O(1/T) error, without assuming a convergence rate. -/
theorem perronIntegral_truncation_bound {f : ℝ → ℂ} {C T : ℝ}
    (hC : 0 ≤ C) (hf : Integrable f) (hb : ∀ t, ‖f t‖ ≤ C*(1+t^2)⁻¹)
    (hT : 0 < T) :
    ‖(∫ t : ℝ, f t) - ∫ t in -T..T, f t‖ ≤ 2*C/T := by
  have ha : Real.pi/2-Real.arctan T ≤ T⁻¹ := by
    rw [← Real.arctan_inv_of_pos hT]
    exact arctan_le_nonneg_argument (inv_nonneg.mpr hT.le)
  exact (perronIntegral_truncation_arctan_bound hf hb T).trans
    (by simpa only [div_eq_mul_inv] using mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 2*C))

private theorem perron_normalization_norm :
    ‖((2*Real.pi : ℝ)⁻¹ : ℂ)‖ = (2*Real.pi)⁻¹ := by
  rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

theorem smoothedPerronKernel_norm_bound {σ x : ℝ} (hσ : 1 ≤ σ) (hx : 0 < x) :
    ‖smoothedPerronKernel σ x‖ ≤ x^σ/2 := by
  have hb := perronIntegral_norm_of_quadratic_bound (smoothedPerronMultiplier_norm_bound hσ hx)
  rw [smoothedPerronKernel, norm_mul, perron_normalization_norm]
  calc
    (2*Real.pi)⁻¹ * ‖∫ t : ℝ, smoothedPerronMultiplier σ x t‖ ≤
      (2*Real.pi)⁻¹ * (x^σ*Real.pi) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = x^σ/2 := by field_simp <;> ring

def zetaSmoothedPerronTruncated (σ x T : ℝ) : ℂ :=
  ((2*Real.pi : ℝ)⁻¹ : ℂ) * ∫ t in -T..T, zetaSmoothedPerronIntegrand σ x t

theorem zetaSmoothedPerron_truncation_bound {σ x T : ℝ}
    (hσ : 1 < σ) (hx : 0 < x) (hT : 0 < T) :
    ‖zetaSmoothedPerronIntegral σ x - zetaSmoothedPerronTruncated σ x T‖ ≤
      ((∑' n, zetaMangoldtWeight σ n)*x^σ)/(Real.pi*T) := by
  have hb := perronIntegral_truncation_bound
    (mul_nonneg (tsum_nonneg (zetaMangoldtWeight_nonneg σ)) (Real.rpow_nonneg hx.le _))
    (zetaSmoothedPerronIntegrand_integrable hσ hx)
    (zetaSmoothedPerronIntegrand_norm_bound hσ hx) hT
  rw [zetaSmoothedPerronIntegral, zetaSmoothedPerronTruncated, ← mul_sub,
    norm_mul, perron_normalization_norm]
  calc
    _ ≤ (2*Real.pi)⁻¹ * (2*((∑' n, zetaMangoldtWeight σ n)*x^σ)/T) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by field_simp <;> ring

/-- The weighted kernel series is absolutely convergent, not only conditionally summable. -/
theorem zetaSmoothedPerron_kernel_series_summable_norm {σ x : ℝ}
    (hσ : 1 < σ) (hx : 0 < x) :
    Summable (fun n => ‖(ArithmeticFunction.vonMangoldt n : ℂ) * smoothedPerronKernel σ (x/n)‖) := by
  apply ((zetaMangoldtWeight_summable hσ).mul_right (x^σ/2)).of_nonneg_of_le
    (fun _ => norm_nonneg _)
  intro n
  have he : (ArithmeticFunction.vonMangoldt n : ℂ) * smoothedPerronKernel σ (x/n) =
      ((2*Real.pi : ℝ)⁻¹ : ℂ) * ∫ t : ℝ,
        LSeries.term zetaMangoldtCoefficient (perronVertical σ t) n *
          smoothedPerronMultiplier σ x t := by
    simp only [zetaSmoothedPerron_term_factor hx, MeasureTheory.integral_const_mul, smoothedPerronKernel]
    ring
  rw [he, norm_mul, perron_normalization_norm]
  have hb := perronIntegral_norm_of_quadratic_bound (zetaSmoothedPerron_term_norm_bound hσ hx n)
  calc
    _ ≤ (2*Real.pi)⁻¹ * ((zetaMangoldtWeight σ n*x^σ)*Real.pi) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by field_simp <;> ring

/-- The truncation bound with an entirely explicit coefficient. -/
theorem zetaSmoothedPerron_truncation_explicit {σ x T : ℝ}
    (hσ : 1 < σ) (hx : 0 < x) (hT : 0 < T) :
    ‖zetaSmoothedPerronIntegral σ x - zetaSmoothedPerronTruncated σ x T‖ ≤
      (2*(σ+1)*x^σ)/((σ-1)^2*Real.pi*T) := by
  have hb : (∑' n, zetaMangoldtWeight σ n) ≤ 2*(σ+1)/(σ-1)^2 := by
    rw [← zetaNegativeLogDerivative_real_series hσ]
    exact (Complex.re_le_norm _).trans (zetaNegativeLogDerivative_norm_upper hσ)
  calc
    _ ≤ ((∑' n, zetaMangoldtWeight σ n)*x^σ)/(Real.pi*T) :=
      zetaSmoothedPerron_truncation_bound hσ hx hT
    _ ≤ (2*(σ+1)/(σ-1)^2*x^σ)/(Real.pi*T) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg hx.le _))
        (by positivity)
    _ = _ := by simp only [div_eq_mul_inv, mul_inv_rev]; ring

/-- Finite-height integrals converge to the actual infinite vertical integral. -/
theorem zetaSmoothedPerronTruncated_tendsto {σ x : ℝ} (hσ : 1 < σ) (hx : 0 < x) :
    Filter.Tendsto (zetaSmoothedPerronTruncated σ x) Filter.atTop
      (nhds (zetaSmoothedPerronIntegral σ x)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Filter.Tendsto (fun T : ℝ =>
      (((∑' n, zetaMangoldtWeight σ n)*x^σ)/Real.pi)*T⁻¹)
      Filter.atTop (nhds 0) := by
    simpa using tendsto_inv_atTop_zero.const_mul (((∑' n, zetaMangoldtWeight σ n)*x^σ)/Real.pi)
  apply squeeze_zero' (Filter.Eventually.of_forall (fun _ => norm_nonneg _)) _ hlim
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with T hT
  rw [norm_sub_rev]
  simpa only [div_mul_eq_div_mul_one_div, one_div] using zetaSmoothedPerron_truncation_bound hσ hx hT

end
end JacobsthalFormal
