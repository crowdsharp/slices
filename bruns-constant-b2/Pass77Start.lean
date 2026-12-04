import TwinBrunSieve.RationalLogCertificates

namespace TwinBrunSieve.Certificate77
abbrev x0 : ℝ := 4000000000000000000

theorem log_x0_lower : (42832826/1000000:ℝ) ≤ Real.log x0 := by
  have h := rational_log_certificate (x:=4000000000000000000) (q:=4000000000000000000/(2^62))
    (lo:=42832826/1000000) (hi:=43) 62 18
    (by norm_num) (by norm_num [abs_div]) (by norm_num)
    (by norm_num [scaledLogApprox,scaledLogError,rationalLogTwo,
      rationalLogApprox,rationalLogError,Finset.sum_range_succ,abs_div])
    (by norm_num [scaledLogApprox,scaledLogError,rationalLogTwo,
      rationalLogApprox,rationalLogError,Finset.sum_range_succ,abs_div])
  norm_num [x0] at h ⊢
  exact h.1
end TwinBrunSieve.Certificate77
