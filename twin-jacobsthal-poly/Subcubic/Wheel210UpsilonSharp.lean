import Subcubic.BT210ConvolutionEnvelope
import Subcubic.BT210SupportBridge
import Subcubic.MertensUnitSieve

/-! The companion's unconditional convolution bound on the actual Subcubic
Upsilon sum. This removes the numerical Upsilon premise at large cutoffs. -/
set_option Elab.async false

namespace Subcubic.Wheel210
open Oppermann

theorem selbergUpsilon_convolution_error {W : ℝ} (hW : 0 ≤ W) :
    |selbergUpsilon W - (756 / (325 * Real.pi ^ 2)) * W| ≤
      (11949 / 10000 : ℝ) * Real.sqrt W := by
  have h := BT.upsilonSum_210_explicit_bound hW
  change |BT.sieveUpsilon (BT.sieveSupport 210 ⌊W⌋₊) - _| ≤ _ at h
  rwa [BT.sieveUpsilon_210_eq_selbergUpsilon hW] at h

theorem upsilon210_leading_coefficient_lt :
    756 / (325 * Real.pi ^ 2) < (2357 / 10000 : ℝ) := by
  apply (div_lt_iff₀ (by positivity : (0 : ℝ) < 325 * Real.pi ^ 2)).mpr
  have hpi := Real.pi_gt_d6
  nlinarith [sq_nonneg (Real.pi - 3141592/1000000)]

theorem selbergUpsilon_lt_237 {W : ℝ} (hW : 1000000 ≤ W) :
    selbergUpsilon W < (237 / 1000 : ℝ) * W := by
  have hW0 : 0 ≤ W := by linarith only [hW]
  have he := (abs_le.mp (selbergUpsilon_convolution_error hW0)).2
  have hs := Real.sq_sqrt hW0
  have hn := Real.sqrt_nonneg W
  have hroot : 1000 ≤ Real.sqrt W := by
    apply (Real.le_sqrt (by norm_num) hW0).mpr
    norm_num
    exact hW
  have hm : 1000 * Real.sqrt W ≤ W := by
    calc
      _ ≤ Real.sqrt W * Real.sqrt W := mul_le_mul_of_nonneg_right hroot hn
      _ = W := by simpa only [pow_two] using hs
  have hc := mul_lt_mul_of_pos_right upsilon210_leading_coefficient_lt
    (by linarith only [hW] : 0 < W)
  linarith only [he, hm, hc, hW]

theorem selbergUpsilon_lt_244_of_large {W : ℝ} (hW : 50000 ≤ W) :
    selbergUpsilon W < (244 / 1000 : ℝ) * W := by
  have hW0 : 0 ≤ W := by linarith only [hW]
  have he := (abs_le.mp (selbergUpsilon_convolution_error hW0)).2
  have hs := Real.sq_sqrt hW0
  have hn := Real.sqrt_nonneg W
  have hroot : 200 ≤ Real.sqrt W := by
    apply (Real.le_sqrt (by norm_num) hW0).mpr
    norm_num
    linarith only [hW]
  have hm : 200 * Real.sqrt W ≤ W := by
    calc
      _ ≤ Real.sqrt W * Real.sqrt W := mul_le_mul_of_nonneg_right hroot hn
      _ = W := by simpa only [pow_two] using hs
  have hc := mul_lt_mul_of_pos_right upsilon210_leading_coefficient_lt
    (by linarith only [hW] : 0 < W)
  linarith only [he, hm, hc, hW]

theorem conditionedUpsilon_lt_237 {W z : ℝ} (hW : 1000000 ≤ W) :
    conditionedUpsilon W z < (237 / 1000 : ℝ) * W :=
  (conditionedUpsilon_le W z).trans_lt (selbergUpsilon_lt_237 hW)

theorem open_interval_unit_absorbed_505_from_cutoff {A B W z : ℝ}
    (hA : 0 ≤ A) (hab : A < B) (hW : 1000000 ≤ W)
    (hWsq : W^2 = (B-A)/(129/20)) :
    ((siftedSet (openInterval 210 A B) z).card : ℝ) <
      (B-A)/((35/8)*selbergDenominator W z-505/1000) :=
  open_interval_unit_absorbed_505 hA hab (by linarith)
    (selbergUpsilon_lt_237 hW).le hWsq

theorem open_interval_unit_absorbed_536_from_large_cutoff {A B W z : ℝ}
    (hA : 0 ≤ A) (hab : A < B) (hW : 50000 ≤ W)
    (hWsq : W^2 = (B-A)/(129/20)) :
    ((siftedSet (openInterval 210 A B) z).card : ℝ) <
      (B-A)/((35/8)*selbergDenominator W z-536/1000) :=
  open_interval_unit_absorbed_536 hA hab (by linarith)
    (selbergUpsilon_lt_244_of_large hW).le hWsq

end Subcubic.Wheel210

/-! The large-cutoff constant-Mertens Phi sieve with its Upsilon and level
calibration premises discharged. The full-J numerical estimates remain explicit. -/
namespace Subcubic.Wheel210
open Oppermann

theorem open_interval_mertensUnitPhi_505_from_cutoff {A B W z c : ℝ}
    (hmertens : PartialMertensInput 100000 (7/25000))
    (hA : 0 ≤ A) (hab : A < B) (hW : 1000000 ≤ W) (hz : 100000 ≤ z)
    (hWz : W < z^2) (hWsq : W^2 = (B-A)/(129/20))
    (hlower : Real.log W+c ≤ (35/8)*fullSelbergDenominator W)
    (hsmall : ∀ Y : ℝ, 1 ≤ Y → (35/8)*fullSelbergDenominator Y ≤ Real.log Y+35/8)
    (hlarge : ∀ Y : ℝ, 200 ≤ Y → (35/8)*fullSelbergDenominator Y ≤ Real.log Y+273/100)
    (hpos : 0 < mertensUnitPhiLower W z (7/25000) c-505/1000) :
    ((siftedSet (openInterval 210 A B) z).card : ℝ) <
      (B-A)/(mertensUnitPhiLower W z (7/25000) c-505/1000) := by
  exact open_interval_mertensUnitPhi_upper hmertens (by norm_num)
    hA hab (by linarith) hz hWz (by norm_num : (0 : ℝ) ≤ 237/1000)
    (by norm_num) (selbergUpsilon_lt_237 hW).le hWsq
    unit_level_calibration.1.le hlower hsmall hlarge hpos

end Subcubic.Wheel210
