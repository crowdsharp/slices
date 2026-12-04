import Subcubic.BTJEnvelope
import Subcubic.BT210EtaZeta
import Subcubic.BT210SupportBridge

/-! The imported asymptotic and eta enclosure on the actual Subcubic full J.
Finite estimates below 50,000 remain separate certificate obligations. -/
set_option Elab.async false
namespace Subcubic.Wheel210

theorem fullSelbergDenominator_eq_bt_jSum {W : ℝ} (hW : 0 ≤ W) :
    fullSelbergDenominator W = BT.jSum 210 W := by
  change fullSelbergDenominator W = BT.selbergJ (BT.sieveSupport 210 ⌊W⌋₊)
  rw [BT.selbergJ_eq_reciprocal_totient
    (fun n hn => (BT.mem_sieveSupport.mp hn).2.1), BT.sieveSupport_210_eq_radicals hW]
  simp only [fullSelbergDenominator, one_div]

theorem fullSelbergDenominator_eta_error {W : ℝ} (hW : 1 ≤ W) :
    |fullSelbergDenominator W - (8 / 35 : ℝ) * (Real.log W + BT.selbergEta 210)| ≤
      (4507 / 1250 : ℝ) / Real.sqrt W := by
  rw [fullSelbergDenominator_eq_bt_jSum (by linarith only [hW])]
  simpa only [density_210] using BT.jSum_210_eta_error_refined hW

theorem fullSelbergDenominator_normalized_eta_error {W : ℝ} (hW : 1 ≤ W) :
    |(35 / 8 : ℝ) * fullSelbergDenominator W - (Real.log W + BT.selbergEta 210)| ≤
      (31549 / 2000 : ℝ) / Real.sqrt W := by
  have h := mul_le_mul_of_nonneg_left (fullSelbergDenominator_eta_error hW)
    (by norm_num : (0 : ℝ) ≤ 35 / 8)
  have heq : (35 / 8 : ℝ) * fullSelbergDenominator W - (Real.log W + BT.selbergEta 210) =
      (35 / 8 : ℝ) * (fullSelbergDenominator W - (8 / 35 : ℝ) * (Real.log W + BT.selbergEta 210)) := by ring
  rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 35 / 8)]
  convert h using 1 <;> ring

theorem fullSelbergDenominator_upper_273_from_50000 {W : ℝ} (hW : 50000 ≤ W) :
    (35 / 8 : ℝ) * fullSelbergDenominator W < Real.log W + 273 / 100 := by
  have h := (abs_le.mp (fullSelbergDenominator_normalized_eta_error (W := W)
    (by linarith only [hW]))).2
  have he := BT.selbergEta_210_add_refined_error_lt_273 hW
  linarith only [h, he]

theorem fullSelbergDenominator_lower_257_from_50000 {W : ℝ} (hW : 50000 ≤ W) :
    Real.log W + 257 / 100 < (35 / 8 : ℝ) * fullSelbergDenominator W := by
  have h := (abs_le.mp (fullSelbergDenominator_normalized_eta_error (W := W)
    (by linarith only [hW]))).1
  have he := BT.selbergEta_210_sub_refined_error_gt_257 hW
  linarith only [h, he]

theorem fullSelbergDenominator_lower_2628_from_1000000 {W : ℝ} (hW : 1000000 ≤ W) :
    Real.log W + 2628 / 1000 < (35 / 8 : ℝ) * fullSelbergDenominator W := by
  have h := (abs_le.mp (fullSelbergDenominator_normalized_eta_error (W := W)
    (by linarith only [hW]))).1
  have he := BT.selbergEta_210_sub_refined_error_gt_2628 hW
  linarith only [h, he]

end Subcubic.Wheel210
