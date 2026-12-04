import Pass90RegularBase
import Pass90LaurentFinal

namespace TwinBrunSieve.Certificate90Fourier
open Certificate76
theorem finite_kernel_inputs : -(337:ℝ)/1000 ≤ scaleLog ∧ linearKernelIntegral regularTheta≤14413/10000 := by
  have h6 := rational_log_certificate (x:=6) (q:=3/4) (lo:=179175/10^5) (hi:=179177/10^5)
    3 20 (by norm_num) (by norm_num [abs_div]) (by norm_num) (by decide +kernel) (by decide +kernel)
  have h7 := rational_log_certificate (x:=7/4) (q:=7/8) (lo:=55961/10^5) (hi:=55963/10^5)
    1 20 (by norm_num) (by norm_num [abs_div]) (by norm_num) (by decide +kernel) (by decide +kernel)
  have hK := rational_log_certificate (x:=130103/40000) (q:=130103/160000) (lo:=117944/10^5) (hi:=117946/10^5)
    2 20 (by norm_num) (by norm_num [abs_div]) (by norm_num) (by decide +kernel) (by decide +kernel)
  constructor
  · unfold scaleLog
    norm_num at h6 h7
    linarith only [h6.2,h7.1]
  · rw [linearKernelIntegral_formula (by norm_num : 0<regularTheta) (by norm_num)]
    norm_num [regularTheta] at *
    linarith only [hK.2]

theorem finite_base_lower {Q : ℝ} (hQ : 1000≤Q) :
    actualSieveA2*((Real.log Q)^2+(5298/1000)*Real.log Q-20) ≤ weightedFiveRoughJ regularTheta Q := by
  have hQ1 : 1≤Q := by linarith
  have hL := Real.log_nonneg hQ1
  have ha : 0<actualSieveA2 := laurent_leading_coefficient_pos
  have hb : 0≤actualSieveA1 := le_trans (by norm_num) Certificate72.linear_coefficient_enclosure.1
  have hc := Certificate90Curve.manuscript_constant_coefficient
  have hA := Certificate90.manuscript_quadratic_coefficient
  have hB := Certificate74.eta_ratio_v31
  have he : actualSieveA1 = actualSieveA2*Certificate72.etaRatio := by
    change _=actualSieveA2*(actualSieveA1/actualSieveA2); field_simp [ha.ne']
  have hm := polynomialAbelMain_lower (θ:=regularTheta) (by norm_num) (by norm_num) hQ1 ha.le hb
    (by linarith only [hc.1] : 0≤actualSieveA0)
  rw [← weightedSieveMain_eq_polynomialAbelMain hQ1] at hm
  have herr := Certificate90.abel_supremum_bound hQ1 (by norm_num : 0<regularTheta) (by norm_num)
  have herr' := (abs_le.mp ((herr.1.trans (min_le_right _ _)).trans herr.2)).1
  have hneg := mul_nonpos_of_nonneg_of_nonpos (show 0≤2*actualSieveA2 by positivity)
    (linearKernelLogIntegral_nonpos (by norm_num : 0<regularTheta) (by norm_num))
  have htail : (2*actualSieveA2+actualSieveA0)/(regularTheta*Q)≤1/100 := by
    rw [div_le_iff₀ (mul_pos (by norm_num : 0<regularTheta) (by linarith))]
    unfold regularTheta; linarith only [hA.2,hc.2,hQ]
  have hI := finite_kernel_inputs.2
  have hs := mul_le_mul_of_nonneg_left (show 5298/1000≤Certificate72.etaRatio-2*linearKernelIntegral regularTheta by
      linarith only [hB.1,hI]) ha.le
  have hs' : actualSieveA2*(5298/1000)*Real.log Q ≤
      (actualSieveA1-2*actualSieveA2*linearKernelIntegral regularTheta)*Real.log Q := by
    apply mul_le_mul_of_nonneg_right _ hL
    rw [he]; linarith only [hs]
  have hBupper : actualSieveA1≤52/100 := by
    rw [he]
    exact (mul_le_mul hA.2.le hB.2.le (le_trans (by norm_num : (0:ℝ)≤818143851/10^8) hB.1.le) (by norm_num)).trans (by norm_num)
  have hi' := mul_le_mul_of_nonneg_left hI hb
  linarith only [hi',hBupper,hc.1,hA.1,hm,herr',hneg,htail,hs']
end TwinBrunSieve.Certificate90Fourier
