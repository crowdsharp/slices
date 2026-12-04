import Subcubic.BTJSupport
import JacobsthalFormal.ZetaSelbergEtaBridgeV228

/-! Reuse the independently checked Zeta eta enclosure with the literal
Brun--Titchmarsh constant. No eta estimate is added as an input. -/
set_option Elab.async false
namespace Subcubic.Wheel210.BT

theorem selbergEta_eq_zeta (M : ℕ) :
    selbergEta M = JacobsthalFormal.selbergEtaZeta M := rfl

theorem selbergEta_210_zeta_bounds :
    (264498 / 100000 : ℝ) < selbergEta 210 ∧
      selbergEta 210 < (264576 / 100000 : ℝ) := by
  simpa only [selbergEta_eq_zeta] using
    JacobsthalFormal.selbergEtaZeta_210_bounds

theorem selbergEta_210_lt_26545 : selbergEta 210 < (5309 / 2000 : ℝ) :=
  selbergEta_210_zeta_bounds.2.trans (by norm_num)

theorem selbergEta_210_gt_2644763933 :
    (2644763933 / 1000000000 : ℝ) < selbergEta 210 :=
  lt_trans (by norm_num) selbergEta_210_zeta_bounds.1

theorem refinedJ_error_le_at_50000 {Y : ℝ} (hY : 50000 ≤ Y) :
    (31549 / 2000 : ℝ) / Real.sqrt Y ≤ 31549 / 440000 := by
  have hY0 : 0 ≤ Y := by linarith only [hY]
  have hroot : (220 : ℝ) ≤ Real.sqrt Y := by
    apply (Real.le_sqrt (by norm_num) hY0).mpr
    norm_num
    linarith only [hY]
  have h := div_le_div_of_nonneg_left
    (by norm_num : (0 : ℝ) ≤ 31549 / 2000) (by norm_num : (0 : ℝ) < 220) hroot
  norm_num at h ⊢
  exact h

theorem selbergEta_210_add_refined_error_lt_273 {Y : ℝ} (hY : 50000 ≤ Y) :
    selbergEta 210 + (31549 / 2000 : ℝ) / Real.sqrt Y < 273 / 100 := by
  linarith only [selbergEta_210_zeta_bounds.2, refinedJ_error_le_at_50000 hY]

theorem selbergEta_210_sub_refined_error_gt_257 {Y : ℝ} (hY : 50000 ≤ Y) :
    (257 / 100 : ℝ) < selbergEta 210 - (31549 / 2000 : ℝ) / Real.sqrt Y := by
  linarith only [selbergEta_210_zeta_bounds.1, refinedJ_error_le_at_50000 hY]

theorem selbergEta_210_sub_refined_error_gt_2628 {Y : ℝ} (hY : 1000000 ≤ Y) :
    (2628 / 1000 : ℝ) < selbergEta 210 - (31549 / 2000 : ℝ) / Real.sqrt Y := by
  have hY0 : 0 ≤ Y := by linarith only [hY]
  have hroot : (1000 : ℝ) ≤ Real.sqrt Y := by
    apply (Real.le_sqrt (by norm_num) hY0).mpr
    norm_num
    exact hY
  have h := div_le_div_of_nonneg_left
    (by norm_num : (0 : ℝ) ≤ 31549 / 2000) (by norm_num : (0 : ℝ) < 1000) hroot
  linarith only [selbergEta_210_zeta_bounds.1, h]

end Subcubic.Wheel210.BT
