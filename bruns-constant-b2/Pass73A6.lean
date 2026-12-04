import Pass73Eta
import TwinBrunSieve.LinearKernel
import TwinBrunSieve.SieveScaleCore
import TwinBrunSieve.RationalLogCertificates

namespace TwinBrunSieve.Certificate73
set_option maxHeartbeats 2000000

private theorem log_scale_upper : Real.log siftingScale ≤ (1789425:ℝ)/10^6 := by
  have h := rational_log_certificate (x:=748251/125000) (q:=748251/1000000)
    (lo:=1789424/1000000) (hi:=1789425/1000000) 3 24
    (by norm_num) (by norm_num [abs_div]) (by norm_num)
    (by norm_num [scaledLogApprox,scaledLogError,rationalLogTwo,
      rationalLogApprox,rationalLogError,Finset.sum_range_succ,abs_div])
    (by norm_num [scaledLogApprox,scaledLogError,rationalLogTwo,
      rationalLogApprox,rationalLogError,Finset.sum_range_succ,abs_div])
  norm_num [siftingScale] at h ⊢
  exact h.2

theorem linear_denominator_coefficient_lower :
    (975373:ℝ)/10^5 ≤ 2 * (Certificate72.etaRatio -
      2 * (∫ v in (0:ℝ)..1, linearKernel (111/100) v)) - 2 * Real.log siftingScale := by
  have h := rational_log_certificate (x:=311/222) (q:=311/222)
    (lo:=3371155/10000000) (hi:=3371156/10000000) 0 24
    (by norm_num) (by norm_num [abs_div]) (by norm_num)
    (by norm_num [scaledLogApprox,scaledLogError,rationalLogTwo,
      rationalLogApprox,rationalLogError,Finset.sum_range_succ,abs_div])
    (by norm_num [scaledLogApprox,scaledLogError,rationalLogTwo,
      rationalLogApprox,rationalLogError,Finset.sum_range_succ,abs_div])
  rw [linearKernel_integral (by norm_num) (by norm_num)]
  norm_num at h ⊢
  linarith only [h.2,eta_ratio_enclosure.1,log_scale_upper]
end TwinBrunSieve.Certificate73
