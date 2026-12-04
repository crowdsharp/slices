import TwinBrunSieve.RationalLogCertificates
import Mathlib.Tactic.IntervalCases

namespace TwinBrunSieve

theorem log_2_six_decimal :
    (693147/10^6 : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ 693148/10^6 := by
  have h := abs_le.mp Real.log_two_near_10
  constructor <;> linarith

theorem log_3_six_decimal :
    (1098612/10^6 : ℝ) ≤ Real.log 3 ∧ Real.log 3 ≤ 1098613/10^6 := by
  have h := rational_log_certificate (x := 3) (q := 3/4)
    (lo := 1098612/10^6) (hi := 1098613/10^6) 2 16
    (by norm_num) (by norm_num [abs_div]) (by norm_num)
    (by norm_num [scaledLogApprox,scaledLogError,rationalLogTwo,
      rationalLogApprox,rationalLogError,Finset.sum_range_succ,abs_div])
    (by norm_num [scaledLogApprox,scaledLogError,rationalLogTwo,
      rationalLogApprox,rationalLogError,Finset.sum_range_succ,abs_div])
  norm_num at h ⊢
  exact h

theorem log_5_six_decimal :
    (1609437/10^6 : ℝ) ≤ Real.log 5 ∧ Real.log 5 ≤ 1609438/10^6 := by
  have h := rational_log_certificate (x := 5) (q := 5/4)
    (lo := 1609437/10^6) (hi := 1609438/10^6) 2 16
    (by norm_num) (by norm_num [abs_div]) (by norm_num)
    (by norm_num [scaledLogApprox,scaledLogError,rationalLogTwo,
      rationalLogApprox,rationalLogError,Finset.sum_range_succ,abs_div])
    (by norm_num [scaledLogApprox,scaledLogError,rationalLogTwo,
      rationalLogApprox,rationalLogError,Finset.sum_range_succ,abs_div])
  norm_num at h ⊢
  exact h

theorem log_7_six_decimal :
    (1945910/10^6 : ℝ) ≤ Real.log 7 ∧ Real.log 7 ≤ 1945911/10^6 := by
  have h := rational_log_certificate (x := 7) (q := 7/8)
    (lo := 1945910/10^6) (hi := 1945911/10^6) 3 16
    (by norm_num) (by norm_num [abs_div]) (by norm_num)
    (by norm_num [scaledLogApprox,scaledLogError,rationalLogTwo,
      rationalLogApprox,rationalLogError,Finset.sum_range_succ,abs_div])
    (by norm_num [scaledLogApprox,scaledLogError,rationalLogTwo,
      rationalLogApprox,rationalLogError,Finset.sum_range_succ,abs_div])
  norm_num at h ⊢
  exact h

end TwinBrunSieve
