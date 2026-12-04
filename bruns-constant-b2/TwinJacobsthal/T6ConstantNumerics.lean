import TwinJacobsthal.T6ConstantNumericalCertificates

namespace TwinJacobsthal
noncomputable section

theorem wheelHarmonic_512_enclosure :
    (268664954/100000000:ℝ)≤wheelHarmonic 512 ∧
      wheelHarmonic 512≤(268664955/100000000:ℝ) := by
  rw [show (512:ℝ)=(512:ℕ) by norm_num,wheelHarmonic_nat_eq_rational]
  constructor
  · simpa only [Rat.cast_div,Rat.cast_ofNat] using
      (Rat.cast_le (K:=ℝ)).mpr t6Constant_H_lower_certificate
  · simpa only [Rat.cast_div,Rat.cast_ofNat] using
      (Rat.cast_le (K:=ℝ)).mpr t6Constant_H_upper_certificate

theorem wheelLogHarmonic_512_enclosure :
    (628059089/100000000:ℝ)≤wheelLogHarmonic 512 ∧
      wheelLogHarmonic 512≤(628059293/100000000:ℝ) := by
  have h := wheelLogHarmonic_rational_bounds 512
  have hl : (628059089/100000000:ℝ)≤
      ((∑ n∈Finset.range 512,wheelLogRationalLower n:ℚ):ℝ) := by
    simpa only [Rat.cast_div,Rat.cast_ofNat] using
      (Rat.cast_le (K:=ℝ)).mpr t6Constant_J_lower_certificate
  have hu : ((∑ n∈Finset.range 512,wheelLogRationalUpper n:ℚ):ℝ)≤
      (628059293/100000000:ℝ) := by
    simpa only [Rat.cast_div,Rat.cast_ofNat] using
      (Rat.cast_le (K:=ℝ)).mpr t6Constant_J_upper_certificate
  exact ⟨hl.trans h.1,h.2.trans hu⟩

theorem wheelCount_512 : wheelCount 512=171 := by
  rw [show (512:ℝ)=(512:ℕ) by norm_num,wheelCount_nat_eq_card,
    t6Constant_wheelCount_certificate]
  norm_num

/-- The center of the finite hyperbola enclosure is certified by interval arithmetic. -/
theorem T6_hyperbola_center_512_enclosure :
    (50763/100000:ℝ)≤
      2*(Real.log ((512:ℝ)^2)/3+sixWheelEulerConstant)*wheelHarmonic 512-
        (2/3)*wheelLogHarmonic 512-(wheelHarmonic 512)^2-T6LogPolynomial ((512:ℝ)^2) ∧
    2*(Real.log ((512:ℝ)^2)/3+sixWheelEulerConstant)*wheelHarmonic 512-
        (2/3)*wheelLogHarmonic 512-(wheelHarmonic 512)^2-T6LogPolynomial ((512:ℝ)^2)≤
      (50765/100000:ℝ) := by
  let L := Real.log ((512:ℝ)^2)
  let H := wheelHarmonic 512
  let G := sixWheelEulerConstant
  let J := wheelLogHarmonic 512
  have hL : 18*(6931471803/10000000000:ℝ)≤L ∧ L≤18*(6931471808/10000000000:ℝ) := by
    have he : L=18*Real.log 2 := by
      dsimp [L]
      rw [show (512:ℝ)^2=2^18 by norm_num,Real.log_pow]
      norm_num
    rw [he]
    constructor <;> linarith [Real.log_two_gt_d9,Real.log_two_lt_d9]
  have hH : (268664954/100000000:ℝ)≤H ∧ H≤268664955/100000000 := wheelHarmonic_512_enclosure
  have hG : (60655630/100000000:ℝ)≤G ∧ G≤60655647/100000000 := sixWheelEulerConstant_enclosure_pass34
  have hJ : (628059089/100000000:ℝ)≤J ∧ J≤628059293/100000000 := wheelLogHarmonic_512_enclosure
  have hH0 : 0≤H := by linarith
  have hL0 : 0≤L := by linarith
  have hG0 : 0≤G := by linarith
  have hhl := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤268664954/100000000) hH.1 2
  have hhu := pow_le_pow_left₀ hH0 hH.2 2
  have hll := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤18*(6931471803/10000000000)) hL.1 2
  have hlu := pow_le_pow_left₀ hL0 hL.2 2
  have hgl : (60655630/100000000:ℝ)*(18*(6931471803/10000000000))≤G*L :=
    mul_le_mul hG.1 hL.1 (by norm_num) hG0
  have hgu : G*L≤(60655647/100000000:ℝ)*(18*(6931471808/10000000000)) :=
    mul_le_mul hG.2 hL.2 hL0 (by norm_num)
  have hpl : ((18*(6931471803/10000000000:ℝ))/3+60655630/100000000)*
      (268664954/100000000)≤(L/3+G)*H :=
    mul_le_mul (by linarith) hH.1 (by norm_num) (by linarith)
  have hpu : (L/3+G)*H≤((18*(6931471808/10000000000:ℝ))/3+60655647/100000000)*
      (268664955/100000000) :=
    mul_le_mul (by linarith) hH.2 hH0 (by norm_num)
  change (50763/100000:ℝ)≤2*(L/3+G)*H-(2/3)*J-H^2-(L^2/18+(2*G/3)*L) ∧
    2*(L/3+G)*H-(2/3)*J-H^2-(L^2/18+(2*G/3)*L)≤(50765/100000:ℝ)
  constructor <;> nlinarith

/-- The full tail error is included; this bounds the integral-defined T6 constant. -/
theorem T6EulerConstant_enclosure :
    (4737/10000:ℝ)≤T6EulerConstant ∧ T6EulerConstant≤(5416/10000:ℝ) := by
  have h := T6EulerConstant_hyperbola_enclosure (r:=(512:ℝ)) (by norm_num)
  rw [wheelCount_512] at h
  have hc := T6_hyperbola_center_512_enclosure
  have ha := abs_le.mp h
  norm_num only at ha
  constructor <;> linarith

end
end TwinJacobsthal
