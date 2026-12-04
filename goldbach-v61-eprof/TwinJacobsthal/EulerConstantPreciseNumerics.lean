import TwinJacobsthal.EulerConstantNumericalCertificates

namespace TwinJacobsthal
noncomputable section

/-- An accelerated harmonic certificate, with its full analytic error included. -/
theorem eulerMascheroniConstant_enclosure_pass34 :
    (57721558/100000000:ℝ)≤Real.eulerMascheroniConstant ∧
      Real.eulerMascheroniConstant≤(57721607/100000000:ℝ) := by
  have h := eulerMascheroniConstant_accelerated_bounds 1023
  have hlo : (7509175672278/1000000000000:ℝ)≤(harmonic 1024:ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using
      (Rat.cast_le (K:=ℝ)).mpr harmonic_1024_precise_lower_certificate
  have hhi : (harmonic 1024:ℝ)≤(7509175672279/1000000000000:ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using
      (Rat.cast_le (K:=ℝ)).mpr harmonic_1024_precise_upper_certificate
  have hl : Real.log (1024:ℝ)=10*Real.log 2 := by
    rw [show (1024:ℝ)=2^10 by norm_num, Real.log_pow]
    norm_num
  norm_num only [acceleratedEulerLower, acceleratedEulerUpper, Nat.reduceAdd,
    Nat.cast_ofNat] at h
  rw [hl] at h
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

theorem log_three_enclosure_pass34 :
    (1098612288/1000000000:ℝ)≤Real.log 3 ∧
      Real.log 3≤(1098612290/1000000000:ℝ) := by
  have hlo := rationalLogLowerPrecise_le_log (n:=3) (k:=2) (m:=20) (by decide) (by decide)
  have hhi := log_le_rationalLogUpperPrecise (n:=3) (k:=2) (m:=20) (by decide) (by decide)
  have hcl : (1098612288/1000000000:ℝ)≤(rationalLogLowerPrecise 3 2 20:ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using
      (Rat.cast_le (K:=ℝ)).mpr log_three_precise_lower_certificate
  have hcu : (rationalLogUpperPrecise 3 2 20:ℝ)≤(1098612290/1000000000:ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using
      (Rat.cast_le (K:=ℝ)).mpr log_three_precise_upper_certificate
  exact ⟨hcl.trans hlo, hhi.trans hcu⟩

theorem sixWheelEulerConstant_enclosure_pass34 :
    (60655630/100000000:ℝ)≤sixWheelEulerConstant ∧
      sixWheelEulerConstant≤(60655647/100000000:ℝ) := by
  unfold sixWheelEulerConstant
  have hγ := eulerMascheroniConstant_enclosure_pass34
  have h3 := log_three_enclosure_pass34
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

end
end TwinJacobsthal
