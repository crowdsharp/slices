import JacobsthalFormal.ZetaDirichletPhaseV224

/-! The de la Vallee Poussin positivity inequality for the actual logarithmic
derivative of zeta. All statements below are unconditional on Re(s)>1. -/
set_option autoImplicit false
namespace JacobsthalFormal
open scoped BigOperators
noncomputable section

theorem zetaNegativeLogDerivative_re_series {s : ℂ} (hs : 1 < s.re) :
    (zetaNegativeLogDerivative s).re =
      ∑' n, zetaMangoldtWeight s.re n * Real.cos (s.im * Real.log n) := by
  rw [zetaNegativeLogDerivative_eq_series hs,
    Complex.re_tsum (zetaMangoldt_series_summable hs)]
  exact tsum_congr (zetaMangoldt_term_re s)

theorem zetaNegativeLogDerivative_real_series {σ : ℝ} (hσ : 1 < σ) :
    (zetaNegativeLogDerivative σ).re = ∑' n, zetaMangoldtWeight σ n := by
  simpa using zetaNegativeLogDerivative_re_series (s := (σ : ℂ)) hσ

/-- Positivity on the real axis, with no unspecified convergence domain. -/
theorem zetaNegativeLogDerivative_real_nonneg {σ : ℝ} (hσ : 1 < σ) :
    0 ≤ (zetaNegativeLogDerivative σ).re := by
  rw [zetaNegativeLogDerivative_real_series hσ]
  exact tsum_nonneg (zetaMangoldtWeight_nonneg σ)

/-- The real-axis value dominates the whole vertical line in norm. -/
theorem zetaNegativeLogDerivative_norm_le_real {s : ℂ} (hs : 1 < s.re) :
    ‖zetaNegativeLogDerivative s‖ ≤ (zetaNegativeLogDerivative (s.re : ℂ)).re := by
  rw [zetaNegativeLogDerivative_eq_series hs,
    zetaNegativeLogDerivative_real_series hs]
  simpa only [zetaMangoldt_term_norm] using
    norm_tsum_le_tsum_norm (zetaMangoldt_series_summable hs).norm

theorem zeta_trig_three_four_one (x : ℝ) :
    3 + 4 * Real.cos x + Real.cos (2*x) = 2 * (1+Real.cos x)^2 := by
  rw [Real.cos_two_mul]
  ring

/-- Exact nonnegative-square identity underlying the zero-free-region argument. -/
theorem zetaNegativeLogDerivative_three_four_one_identity {σ : ℝ} (hσ : 1 < σ)
    (t : ℝ) :
    3*(zetaNegativeLogDerivative σ).re +
      4*(zetaNegativeLogDerivative ((σ : ℂ)+Complex.I*t)).re +
      (zetaNegativeLogDerivative ((σ : ℂ)+Complex.I*(2*t))).re =
      ∑' n, 2*zetaMangoldtWeight σ n*(1+Real.cos (t*Real.log n))^2 := by
  have hs0 := (Complex.hasSum_re (zetaMangoldt_series_summable
    (s := (σ : ℂ)) hσ).hasSum).summable
  have hs1 := (Complex.hasSum_re (zetaMangoldt_series_summable
    (s := (σ : ℂ)+Complex.I*t) (by simpa using hσ)).hasSum).summable
  have hs2 := (Complex.hasSum_re (zetaMangoldt_series_summable
    (s := (σ : ℂ)+Complex.I*(2*t)) (by simpa using hσ)).hasSum).summable
  simp only [zetaMangoldt_term_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul, one_mul, mul_zero, sub_zero,
    add_zero, zero_add, Real.cos_zero, mul_one] at hs0 hs1 hs2
  rw [zetaNegativeLogDerivative_real_series hσ,
    zetaNegativeLogDerivative_re_series (by simpa using hσ),
    zetaNegativeLogDerivative_re_series (by simpa using hσ)]
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat,
    zero_mul, one_mul, mul_zero, sub_zero, add_zero, zero_add]
  rw [← tsum_mul_left, ← tsum_mul_left, ← (hs0.mul_left 3).tsum_add (hs1.mul_left 4),
    ← ((hs0.mul_left 3).add (hs1.mul_left 4)).tsum_add hs2]
  apply tsum_congr
  intro n
  rw [show 2*t*Real.log n = 2*(t*Real.log n) by ring, Real.cos_two_mul]
  ring

/-- The 3,4,1 inequality used to exclude zeros near the line Re(s)=1. -/
theorem zetaNegativeLogDerivative_three_four_one {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    0 ≤ 3*(zetaNegativeLogDerivative σ).re +
      4*(zetaNegativeLogDerivative ((σ : ℂ)+Complex.I*t)).re +
      (zetaNegativeLogDerivative ((σ : ℂ)+Complex.I*(2*t))).re := by
  rw [zetaNegativeLogDerivative_three_four_one_identity hσ]
  exact tsum_nonneg (fun n => mul_nonneg
    (mul_nonneg (by norm_num) (zetaMangoldtWeight_nonneg σ n)) (sq_nonneg _))

end
end JacobsthalFormal
