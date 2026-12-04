import Subcubic.Harmonic1860Certificate
import Subcubic.SelbergTailLogCertificates
import Subcubic.SelbergFamilyLowerBound
import Subcubic.WheelLogBounds

/-! The explicit 3.03994 constant and the infinite branch of Lemma 4.5. -/
namespace Subcubic

theorem selberg_tail_constant_gt :
    (303994/100000:ℝ) <
      4*((oddHarmonic 1860:ℝ)-Real.log 3721/2+
        Real.log (11163/3757)/12+Real.log (18605/4021)/60+
        (4/630)*Real.log (26047/6661)) := by
  have hh := HarmonicCertificate.harmonic_1860_lower
  have h0 := log_3721_upper
  have h3 := log_wheel_three_lower
  have h5 := log_wheel_five_lower
  have h7 := log_wheel_seven_lower
  linarith

theorem selberg_tail_303994 {W : ℝ} (hW : 3721 ≤ W) :
    (303994/100000:ℝ) < 4*(oddSelbergDenominator W-Real.log W/2) := by
  have hm := selberg_log_wheel_lower_bound hW
  have h3 := wheel_three_log_lower hW
  have h5 := wheel_five_log_lower hW
  have h7 := wheel_seven_log_lower hW
  have hc := selberg_tail_constant_gt
  rw [Real.log_div (by linarith : W ≠ 0) (by norm_num)] at hm
  linarith

theorem selberg_tail_303 {W : ℝ} (hW : 3721 ≤ W) :
    (303/100:ℝ) < 4*(oddSelbergDenominator W-Real.log W/2) := by
  have h := selberg_tail_303994 hW
  linarith

end Subcubic
