import TwinBrunSieve.DivisorAnalyticReduction

/-! Cancellation and elementary inequalities for the large-cutoff error. -/
namespace TwinBrunSieve
set_option maxHeartbeats 1500000

noncomputable def harmonicSecondError (M : ℕ) : ℝ :=
  (harmonic M : ℝ)-Real.log M-Real.eulerMascheroniConstant-
    (1/(2*(M : ℝ))-1/(12*(M : ℝ)^2))

noncomputable def hyperbolaLogGap (x : ℝ) (M : ℕ) : ℝ := Real.log x-2*Real.log M

theorem log_square_gap {m x : ℝ} (hm : 0 < m)
    (hlo : m^2 ≤ x) (hhi : x ≤ (m+1)^2) :
    0 ≤ Real.log x-2*Real.log m ∧ Real.log x-2*Real.log m ≤ 2/m := by
  have hm1 : 0 < m+1 := by linarith
  have hx : 0 < x := lt_of_lt_of_le (sq_pos_of_pos hm) hlo
  have hL := Real.log_le_log (sq_pos_of_pos hm) hlo
  have hU := Real.log_le_log hx hhi
  rw [Real.log_pow] at hL hU
  norm_num only [Nat.cast_ofNat] at hL hU
  have hr := Real.log_le_sub_one_of_pos (div_pos hm1 hm)
  rw [Real.log_div hm1.ne' hm.ne'] at hr
  have he : (m+1)/m-1 = 1/m := by field_simp <;> ring
  rw [he] at hr
  simp only [div_eq_mul_inv,one_mul] at *
  constructor <;> linarith

theorem harmonicSecondError_bounds {M : ℕ} (hM : 1 ≤ M) :
    0 ≤ harmonicSecondError M ∧ harmonicSecondError M ≤ 1/(120*(M : ℝ)^4) := by
  have h := harmonic_integer_accelerated hM
  unfold harmonicSecondError
  simp only [div_eq_mul_inv,mul_inv_rev,inv_pow] at *
  constructor <;> linarith

/-- Exact cancellation of the leading log(M)/M term before taking bounds. -/
theorem divisor_error_cancelled_expansion {x : ℝ} {M : ℕ} (hx : 0 < x)
    (hlo : M*M ≤ ⌊x⌋₊) (hhi : ⌊x⌋₊ < (M+1)*(M+1)) :
    divisorLogError (2*Real.eulerMascheroniConstant)
      (Real.eulerMascheroniConstant^2-2*firstStieltjesConstant) x =
    -(hyperbolaLogGap x M)^2/2+hyperbolaLogGap x M/(M : ℝ)-
      (hyperbolaLogGap x M+1)/(6*(M : ℝ)^2)-
      ((harmonic M : ℝ)-Real.log M-Real.eulerMascheroniConstant)^2+
      2*(Real.log M+hyperbolaLogGap x M)*harmonicSecondError M-
      2*(stieltjesCenter M-firstStieltjesConstant)+2*weightedHarmonicError x M := by
  rw [divisor_error_hyperbola_expansion hx hlo hhi]
  unfold hyperbolaLogGap harmonicSecondError
  simp only [div_eq_mul_inv,mul_inv_rev,inv_pow]
  ring

/-- Pure algebra: all remaining signed terms fit within t+t^2. -/
theorem divisor_cancelled_algebra_bound {t d delta a rho w : ℝ}
    (ht : 0 ≤ t) (hd0 : 0 ≤ d) (hd2 : d ≤ 2*t) (hd1 : d ≤ 1)
    (hdelta0 : 0 ≤ delta) (hdelta : delta ≤ t/2)
    (ha0 : 0 ≤ a) (ha : a ≤ t^2/60)
    (hrho : |rho| ≤ t^2/12) (hw : |w| ≤ t/2+t^2/12) :
    |-d^2/2+d*t-(d+1)*t^2/6-delta^2+a-2*rho+2*w| ≤ t+t^2 := by
  have hdquad : 0 ≤ -d^2/2+d*t ∧ -d^2/2+d*t ≤ t^2/2 := by
    constructor <;> nlinarith [mul_nonneg hd0 (sub_nonneg.mpr hd2),sq_nonneg (d-t)]
  have hdt : 0 ≤ (d+1)*t^2/6 ∧ (d+1)*t^2/6 ≤ t^2/3 := by
    constructor
    · positivity
    · nlinarith [mul_le_mul_of_nonneg_right hd1 (sq_nonneg t)]
  have hdeltaSq : delta^2 ≤ t^2/4 := by
    have h := (sq_le_sq₀ hdelta0 (by positivity : 0 ≤ t/2)).mpr hdelta
    nlinarith
  have hr := abs_le.mp hrho
  have hw' := abs_le.mp hw
  apply abs_le.mpr
  constructor <;> nlinarith [sq_nonneg delta,sq_nonneg t]

end TwinBrunSieve
