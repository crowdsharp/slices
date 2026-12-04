import TwinBrunSieve.StieltjesConstant
import TwinBrunSieve.StieltjesSumCertificate

namespace TwinBrunSieve
set_option maxHeartbeats 2000000

/-- The actual first Stieltjes constant, not a parameter, lies in this box. -/
theorem firstStieltjesConstant_numeric :
    -(728159/10^7 : ℝ) ≤ firstStieltjesConstant ∧
      firstStieltjesConstant ≤ -(728158/10^7) := by
  have hc := firstStieltjesConstant_enclosure (n:=64) (by decide)
  have hs := stieltjes_log_sum_64
  have hl := stieltjes_log_64
  have hl0 : (0 : ℝ) ≤ 41588830827/10000000000 := by norm_num
  have hlog0 : 0 ≤ Real.log (64 : ℝ) := Real.log_nonneg (by norm_num)
  have hsqL := (sq_le_sq₀ hl0 hlog0).mpr hl.1
  have hsqU := (sq_le_sq₀ hlog0 (by norm_num : (0 : ℝ) ≤ 103972077099/25000000000)).mpr hl.2
  norm_num [stieltjesCenter,stieltjesRadius] at hc
  constructor <;> nlinarith

end TwinBrunSieve
