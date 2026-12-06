import JacobsthalFormal.PerronKernelBoundsV224

/-! Absolute convergence and the infinite-height Perron sum/integral interchange
for the actual von Mangoldt series, not an assumed Dirichlet-series expansion. -/
set_option autoImplicit false
namespace JacobsthalFormal
open MeasureTheory
noncomputable section

theorem zetaMangoldt_vertical_term_continuous (σ : ℝ) (n : ℕ) :
    Continuous (fun t => LSeries.term zetaMangoldtCoefficient (perronVertical σ t) n) := by
  exact (show Continuous (fun s => LSeries.term zetaMangoldtCoefficient s n) from
    continuous_iff_continuousAt.mpr (fun s =>
      (LSeries.hasDerivAt_term zetaMangoldtCoefficient n s).continuousAt)).comp
        (perronVertical_continuous σ)

theorem zetaNegativeLogDerivative_vertical_continuous {σ : ℝ} (hσ : 1 < σ) :
    Continuous (fun t => zetaNegativeLogDerivative (perronVertical σ t)) := by
  have hc := continuous_tsum (zetaMangoldt_vertical_term_continuous σ)
    (zetaMangoldtWeight_summable hσ)
    (fun n t => le_of_eq (by simpa using zetaMangoldt_term_norm (perronVertical σ t) n))
  convert hc using 1
  ext t
  exact zetaNegativeLogDerivative_eq_series (by simpa using hσ)

def zetaSmoothedPerronIntegrand (σ x t : ℝ) : ℂ :=
  zetaNegativeLogDerivative (perronVertical σ t) * smoothedPerronMultiplier σ x t

theorem zetaSmoothedPerron_term_norm_bound {σ x : ℝ} (hσ : 1 < σ) (hx : 0 < x)
    (n : ℕ) (t : ℝ) :
    ‖LSeries.term zetaMangoldtCoefficient (perronVertical σ t) n *
      smoothedPerronMultiplier σ x t‖ ≤
      (zetaMangoldtWeight σ n * x^σ) * (1+t^2)⁻¹ := by
  rw [norm_mul, zetaMangoldt_term_norm, perronVertical_re, mul_assoc]
  exact mul_le_mul_of_nonneg_left (smoothedPerronMultiplier_norm_bound hσ.le hx t)
    (zetaMangoldtWeight_nonneg σ n)

theorem zetaSmoothedPerronIntegrand_norm_bound {σ x : ℝ} (hσ : 1 < σ) (hx : 0 < x)
    (t : ℝ) :
    ‖zetaSmoothedPerronIntegrand σ x t‖ ≤
      ((∑' n, zetaMangoldtWeight σ n) * x^σ) * (1+t^2)⁻¹ := by
  have hs : 1 < (perronVertical σ t).re := by simpa using hσ
  have hn : ‖zetaNegativeLogDerivative (perronVertical σ t)‖ ≤ ∑' n, zetaMangoldtWeight σ n := by
    rw [zetaNegativeLogDerivative_eq_series hs]
    simpa only [zetaMangoldt_term_norm, perronVertical_re] using
      norm_tsum_le_tsum_norm (zetaMangoldt_series_summable hs).norm
  rw [zetaSmoothedPerronIntegrand, norm_mul, mul_assoc]
  exact mul_le_mul hn (smoothedPerronMultiplier_norm_bound hσ.le hx t)
    (norm_nonneg _) (tsum_nonneg (zetaMangoldtWeight_nonneg σ))

theorem zetaSmoothedPerronIntegrand_integrable {σ x : ℝ} (hσ : 1 < σ) (hx : 0 < x) :
    Integrable (zetaSmoothedPerronIntegrand σ x) := by
  exact (integrable_inv_one_add_sq.const_mul ((∑' n, zetaMangoldtWeight σ n)*x^σ)).mono'
    ((zetaNegativeLogDerivative_vertical_continuous hσ).mul
      (smoothedPerronMultiplier_continuous (by linarith) x)).aestronglyMeasurable
    (ae_of_all _ (zetaSmoothedPerronIntegrand_norm_bound hσ hx))

/-- The majorant is summable in n and integrable over the entire vertical line. -/
theorem zetaSmoothedPerron_hasSum_integral {σ x : ℝ} (hσ : 1 < σ) (hx : 0 < x) :
    HasSum (fun n => ∫ t : ℝ,
      LSeries.term zetaMangoldtCoefficient (perronVertical σ t) n *
        smoothedPerronMultiplier σ x t)
      (∫ t : ℝ, zetaSmoothedPerronIntegrand σ x t) := by
  apply hasSum_integral_of_dominated_convergence
    (fun n t => (zetaMangoldtWeight σ n * x^σ) * (1+t^2)⁻¹)
  · intro n
    exact ((zetaMangoldt_vertical_term_continuous σ n).mul
      (smoothedPerronMultiplier_continuous (by linarith) x)).aestronglyMeasurable
  · intro n
    exact ae_of_all _ (zetaSmoothedPerron_term_norm_bound hσ hx n)
  · exact ae_of_all _ (fun t => ((zetaMangoldtWeight_summable hσ).mul_right (x^σ)).mul_right _)
  · simp only [tsum_mul_right]
    exact integrable_inv_one_add_sq.const_mul _
  · refine ae_of_all _ (fun t => ?_)
    have hs : 1 < (perronVertical σ t).re := by simpa using hσ
    simpa only [← zetaNegativeLogDerivative_eq_series hs, zetaSmoothedPerronIntegrand]
      using (zetaMangoldt_series_summable hs).hasSum.mul_right (smoothedPerronMultiplier σ x t)

/-- Multiplication by x^s converts each Dirichlet term to the kernel at x/n. -/
theorem zetaSmoothedPerron_term_factor {x : ℝ} (hx : 0 < x) (σ t : ℝ) (n : ℕ) :
    LSeries.term zetaMangoldtCoefficient (perronVertical σ t) n *
        smoothedPerronMultiplier σ x t =
      (ArithmeticFunction.vonMangoldt n : ℂ) * smoothedPerronMultiplier σ (x/n) t := by
  by_cases hn : n = 0
  · subst n
    simp
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hp : Complex.exp (perronVertical σ t * (Real.log x : ℂ)) / (n : ℂ)^(perronVertical σ t) =
      Complex.exp (perronVertical σ t * (Real.log (x/n) : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero hnC, ← Complex.exp_sub]
    congr 1
    rw [Real.log_div hx.ne' hnR.ne']
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_log hnR.le]
    push_cast
    ring
  rw [LSeries.term_of_ne_zero hn]
  dsimp [smoothedPerronMultiplier, zetaMangoldtCoefficient]
  rw [show (ArithmeticFunction.vonMangoldt n : ℂ) / (n : ℂ)^perronVertical σ t *
        (Complex.exp (perronVertical σ t * (Real.log x : ℂ)) /
          (perronVertical σ t * (perronVertical σ t + 1))) =
      (ArithmeticFunction.vonMangoldt n : ℂ) *
        (Complex.exp (perronVertical σ t * (Real.log x : ℂ)) / (n : ℂ)^perronVertical σ t) /
          (perronVertical σ t * (perronVertical σ t + 1)) by ring]
  rw [hp]
  ring

def zetaSmoothedPerronIntegral (σ x : ℝ) : ℂ :=
  ((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ t : ℝ, zetaSmoothedPerronIntegrand σ x t

/-- Actual -zeta'/zeta is now linked to the weighted Mangoldt kernel series. -/
theorem zetaSmoothedPerron_hasSum_kernel {σ x : ℝ} (hσ : 1 < σ) (hx : 0 < x) :
    HasSum (fun n => (ArithmeticFunction.vonMangoldt n : ℂ) * smoothedPerronKernel σ (x/n))
      (zetaSmoothedPerronIntegral σ x) := by
  have h := (zetaSmoothedPerron_hasSum_integral hσ hx).mul_left ((2*Real.pi : ℝ)⁻¹ : ℂ)
  convert h using 1
  · funext n
    simp only [zetaSmoothedPerron_term_factor hx, integral_const_mul,
      smoothedPerronKernel]
    ring
  · rfl

theorem zetaSmoothedPerron_eq_kernel_series {σ x : ℝ} (hσ : 1 < σ) (hx : 0 < x) :
    zetaSmoothedPerronIntegral σ x =
      ∑' n, (ArithmeticFunction.vonMangoldt n : ℂ) * smoothedPerronKernel σ (x/n) :=
  (zetaSmoothedPerron_hasSum_kernel hσ hx).tsum_eq.symm

end
end JacobsthalFormal
