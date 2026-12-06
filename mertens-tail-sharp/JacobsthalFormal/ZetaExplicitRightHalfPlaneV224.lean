import JacobsthalFormal.ZetaLogDerivativePositivityV224
import JacobsthalFormal.MertensDirichletEulerV224
import Mathlib.NumberTheory.Harmonic.ZetaAsymp

/-! Uniform quantitative bounds in the open right half-plane. These are genuine
estimates of zeta and its logarithmic derivative, not prime-distribution
hypotheses. They do not yet give a zero-free region to the left of Re(s)=1. -/
set_option autoImplicit false
namespace JacobsthalFormal
open scoped BigOperators
noncomputable section

/-- Integral comparison gives an explicit upper bound at every real σ>1. -/
theorem zeta_real_series_upper {σ : ℝ} (hσ : 1 < σ) :
    mertensDirichletZeta σ ≤ σ/(σ-1) := by
  have h := ZetaAsymptotics.zeta_limit_aux1 hσ
  rw [← mertensDirichletZeta_shift hσ] at h
  have hp : 0 ≤ ZetaAsymptotics.termTSum σ :=
    tsum_nonneg (fun n => ZetaAsymptotics.term_nonneg (n+1) σ)
  have he : σ/(σ-1) = 1+1/(σ-1) := by field_simp [ne_of_gt (sub_pos.mpr hσ)] <;> ring
  rw [he]
  nlinarith only [h, mul_nonneg (show 0 ≤ σ by linarith) hp]

/-- A uniform coefficient bound controls the full complex series. -/
theorem zeta_bounded_coefficient_norm {f : ℕ → ℂ} {s : ℂ}
    (hs : 1 < s.re) (hf : ∀ n, ‖f n‖ ≤ 1) :
    ‖LSeries f s‖ ≤ mertensDirichletZeta s.re := by
  have hsum : LSeriesSummable f s :=
    LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ => hf n) hs
  have hmaj : Summable (fun n : ℕ => (n : ℝ)^(-s.re)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  refine (norm_tsum_le_tsum_norm hsum.norm).trans ?_
  apply hsum.norm.tsum_le_tsum _ hmaj
  intro n
  rw [LSeries.norm_term_eq]
  by_cases hn : n = 0
  · subst n
    simp [Real.zero_rpow (show -s.re ≠ 0 by linarith)]
  · rw [if_neg hn, Real.rpow_neg (Nat.cast_nonneg _)]
    simpa only [one_div] using
      div_le_div_of_nonneg_right (hf n) (Real.rpow_nonneg (Nat.cast_nonneg n) s.re)

/-- Explicit vertical-line upper bound for the actual zeta function. -/
theorem zeta_norm_upper {s : ℂ} (hs : 1 < s.re) :
    ‖riemannZeta s‖ ≤ s.re/(s.re-1) := by
  rw [← LSeries_one_eq_riemannZeta hs]
  exact (zeta_bounded_coefficient_norm hs (fun _ => by simp)).trans
    (zeta_real_series_upper hs)

/-- The Mobius inverse supplies a quantitative lower bound, uniform in height. -/
theorem zeta_norm_lower {s : ℂ} (hs : 1 < s.re) :
    (s.re-1)/s.re ≤ ‖riemannZeta s‖ := by
  let μ : ℕ → ℂ := fun n => (ArithmeticFunction.moebius n : ℂ)
  have hm : ∀ n, ‖μ n‖ ≤ 1 := by
    intro n
    change ‖((ArithmeticFunction.moebius n : ℤ) : ℂ)‖ ≤ 1
    rw [Complex.norm_intCast]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
  have hmul : riemannZeta s * LSeries μ s = 1 := by
    rw [← LSeries_one_eq_riemannZeta hs]
    exact LSeries_one_mul_Lseries_moebius hs
  have hb := (zeta_bounded_coefficient_norm hs hm).trans (zeta_real_series_upper hs)
  have hnorm : 1 = ‖riemannZeta s‖ * ‖LSeries μ s‖ := by
    simpa only [norm_mul, norm_one] using (congrArg norm hmul).symm
  have h := mul_le_mul_of_nonneg_left hb (norm_nonneg (riemannZeta s))
  rw [← hnorm] at h
  have hden : 0 < s.re-1 := sub_pos.mpr hs
  have hσ : 0 < s.re := lt_trans zero_lt_one hs
  apply (div_le_iff₀ hσ).mpr
  have h' := (le_div_iff₀ hden).mp (show 1 ≤ (‖riemannZeta s‖*s.re)/(s.re-1) by
    simpa only [mul_div_assoc] using h)
  simpa using h'

/-- Explicit absolute convergence majorant for the von Mangoldt weights. -/
theorem zetaMangoldtWeight_le_power {σ : ℝ} (hσ : 1 < σ) (n : ℕ) :
    zetaMangoldtWeight σ n ≤
      (2/(σ-1))*(n : ℝ)^(-((σ+1)/2)) := by
  by_cases hn : n = 0
  · subst n
    simp [zetaMangoldtWeight, Real.zero_rpow (show -((σ+1)/2) ≠ 0 by linarith)]
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hδ : 0 < (σ-1)/2 := by linarith
  have hlog := Real.log_le_rpow_div hnR.le hδ
  have hΛ := ArithmeticFunction.vonMangoldt_le_log (n := n)
  have hpow : 0 ≤ (n : ℝ)^σ := Real.rpow_nonneg hnR.le _
  calc
    zetaMangoldtWeight σ n ≤ ((n : ℝ)^((σ-1)/2)/((σ-1)/2))/(n : ℝ)^σ :=
      div_le_div_of_nonneg_right (hΛ.trans hlog) hpow
    _ = (2/(σ-1))*(n : ℝ)^(-((σ+1)/2)) := by
      rw [div_right_comm, ← Real.rpow_sub hnR]
      rw [show (σ-1)/2-σ = -((σ+1)/2) by ring]
      field_simp <;> ring

/-- A fully explicit logarithmic-derivative bound, uniform over every height. -/
theorem zetaNegativeLogDerivative_norm_upper {s : ℂ} (hs : 1 < s.re) :
    ‖zetaNegativeLogDerivative s‖ ≤ 2*(s.re+1)/(s.re-1)^2 := by
  have hmid : 1 < (s.re+1)/2 := by linarith
  have hc : 0 ≤ 2/(s.re-1) := div_nonneg (by norm_num) (sub_pos.mpr hs).le
  have hsum := (Real.summable_nat_rpow.mpr (show -((s.re+1)/2) < -1 by linarith)).mul_left
    (2/(s.re-1))
  have h := (zetaMangoldtWeight_summable hs).tsum_le_tsum (zetaMangoldtWeight_le_power hs) hsum
  rw [tsum_mul_left] at h
  have h' := mul_le_mul_of_nonneg_left (zeta_real_series_upper hmid) hc
  have hbound := (zetaNegativeLogDerivative_norm_le_real hs).trans
    ((zetaNegativeLogDerivative_real_series hs).le.trans (h.trans h'))
  have hden : s.re - 1 ≠ 0 := sub_ne_zero.mpr hs.ne'
  have hratio : (s.re + 1) / 2 / ((s.re + 1) / 2 - 1) =
      (s.re + 1) / (s.re - 1) := by
    rw [show (s.re + 1) / 2 - 1 = (s.re - 1) / 2 by ring,
      div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0)]
  rw [hratio] at hbound
  convert hbound using 1
  rw [pow_two]
  field_simp [hden] <;> ring

end
end JacobsthalFormal
