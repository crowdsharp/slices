import Pass90RankBound
import Pass90NearSequences

namespace TwinBrunSieve.Certificate90Fourier
open Certificate74 Filter Set
private theorem log_ten_thousand : Real.log (10000:ℝ) ≤ 10 := by
  have h := Real.log_le_log (by norm_num : (0:ℝ)<10000) (by norm_num : (10000:ℝ)≤2^14)
  rw [Real.log_pow] at h
  norm_num only [Nat.cast_ofNat] at h
  linarith only [h,Real.log_two_lt_d9]

theorem finite_length_large {y : ℝ} (hy : 0<y) (hl : 250≤Real.log y) :
    10^40 ≤ y := by
  apply (Real.log_le_log_iff (by positivity) hy).mp
  have h : Real.log (10:ℝ)≤4*Real.log 2 := by
    simpa only [Real.log_pow,Nat.cast_ofNat] using
      Real.log_le_log (by norm_num : (0:ℝ)<10) (by norm_num : (10:ℝ)≤2^4)
  rw [Real.log_pow]
  push_cast
  linarith only [hl,h,Real.log_two_lt_d9]

private theorem entropy_half {s : ℝ} (hs : 0<s) : -s*Real.log s≤1/2 := by
  have h := Real.add_one_le_exp (-Real.log s-1)
  rw [Real.exp_sub,Real.exp_neg,Real.exp_log hs] at h
  have h2 := Real.add_one_le_exp (1:ℝ)
  have hh := mul_le_mul_of_nonneg_right h hs.le
  have he : s⁻¹/Real.exp 1*s=(Real.exp 1)⁻¹ := by field_simp [hs.ne']
  rw [he] at hh
  have hu : (Real.exp 1)⁻¹≤1/2 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) (by linarith only [h2])
  linarith only [hh,hu]

/-- Uniform side-interval excess obtained from the printed all-origin count. -/
theorem side_ratio_bound {l s : ℝ} (hl : 270≤l) (hs : 1/10000≤s) (hs1 : s≤1) :
    s*l*(l+53/5)/((l+Real.log s)*(l+Real.log s+97/10)) ≤ s+79/10000 := by
  have hs0 : 0<s := by linarith
  have hlog0 := Real.log_nonpos hs0.le hs1
  have hlog : -10≤Real.log s := by
    have h := Real.log_le_log (by norm_num : (0:ℝ)<1/10000) hs
    rw [Real.log_div (by norm_num) (by norm_num),Real.log_one,zero_sub] at h
    linarith only [log_ten_thousand,h]
  have hD : 0<(l+Real.log s)*(l+Real.log s+97/10) := mul_pos (by linarith) (by linarith)
  have hD' : (l-10)^2 ≤ (l+Real.log s)*(l+Real.log s+97/10) := by
    rw [pow_two]
    exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have hp : (19/10)*l+97/20 ≤ (79/10000)*(l-10)^2 := by
    nlinarith only [sq_nonneg (l-270),hl]
  have he := entropy_half hs0
  have h1 := mul_le_mul_of_nonneg_right hs1 (by linarith only [hl] : 0≤(9/10)*l)
  have h2 := mul_le_mul_of_nonneg_right he (by linarith only [hl] : 0≤2*l+97/10)
  rw [div_le_iff₀ hD]
  nlinarith only [h1,h2,mul_nonneg hs0.le (sq_nonneg (Real.log s)),hp,hD']

theorem sublength_inputs {y s : ℝ} (hy : 0<y) (hl : 270≤Real.log y) (hs : 1/10000≤s) :
    500000000000 ≤ s*y ∧ 97/10 ≤ printedShift (s*y) := by
  have h0 : 0<s := by linarith
  have h := Real.log_le_log (by norm_num : (0:ℝ)<1/10000) hs
  rw [Real.log_div (by norm_num) (by norm_num),Real.log_one,zero_sub] at h
  have hlog : 250≤Real.log (s*y) := by rw [Real.log_mul h0.ne' hy.ne']; linarith only [hl,h,log_ten_thousand]
  have hbig := finite_length_large (mul_pos h0 hy) hlog
  exact ⟨by linarith only [hbig], (by norm_num : (97:ℝ)/10≤973/100).trans (Certificate90.shift_for_later_wheels hbig hlog)⟩
end TwinBrunSieve.Certificate90Fourier
