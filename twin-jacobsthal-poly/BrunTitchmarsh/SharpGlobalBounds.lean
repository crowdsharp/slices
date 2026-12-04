import BrunTitchmarsh.SharpModerateCells
import BrunTitchmarsh.SharpAnalyticTail
import BrunTitchmarsh.ExtendedBridgeCells
import BrunTitchmarsh.SmallLengthPrimeBounds

/-! Unconditional all-length inequalities at the manuscript's two sharp constants. -/
namespace BrunTitchmarsh

theorem primeCounting_weaken_shift {x y C D : ℝ} (hy : 0 ≤ y)
    (hC : 0 < Real.log y + C) (hCD : C ≤ D)
    (hbound : intervalPrimeCount x y < 2 * y / (Real.log y + D)) :
    intervalPrimeCount x y < 2 * y / (Real.log y + C) :=
  hbound.trans_le (div_le_div_of_nonneg_left (by positivity) hC (by linarith))

theorem primeCounting_131_all_lengths {x y : ℝ} (hx : 0 ≤ x) (hy : 50 ≤ y) :
    intervalPrimeCount x y < 2 * y / (Real.log y + 131 / 100) := by
  by_cases h26 : y ≤ 26000
  · exact primeCounting_sharp_moderate hx hy h26
  by_cases h800 : y ≤ 800000000
  · apply primeCounting_weaken_shift (D := 121 / 50) (by linarith) _ (by norm_num)
      (primeCounting_finite_bridge_800000000 (by linarith) h800)
    have hlog := Real.log_nonneg (by linarith : 1 ≤ y)
    linarith
  exact primeCounting_sharp_analytic_tail (by linarith)

theorem primeCounting_global_sharp {x y : ℝ} (hx : 0 ≤ x) (hy : 1 < y) :
    intervalPrimeCount x y < 2 * y / (Real.log y + globalSharpConstant) := by
  by_cases h50 : y ≤ 50
  · exact primeCounting_global_sharp_small hx hy h50
  have hC : globalSharpConstant ≤ (131 / 100 : ℝ) :=
    globalSharpConstant_le_nine_tenths.trans (by norm_num)
  apply primeCounting_weaken_shift (by linarith) _ hC
    (primeCounting_131_all_lengths hx (by linarith))
  have hlog := Real.log_pos hy
  have hpos := globalSharpConstant_pos
  linarith

theorem primeCounting_twin_sharp {x y : ℝ} (hx : 5 ≤ x) (hy : 1 < y) :
    intervalPrimeCount x y < 2 * y / (Real.log y + twinSharpConstant) := by
  by_cases h50 : y ≤ 50
  · exact primeCounting_twin_sharp_small hx hy h50
  apply primeCounting_weaken_shift (by linarith) _ twinSharpConstant_le_131
    (primeCounting_131_all_lengths (by linarith) (by linarith))
  have hlog := Real.log_pos hy
  have hpos := twinSharpConstant_pos
  linarith

theorem primeCounting_shifted13_sharp {x y : ℝ} (hx : 13 ≤ x) (hy : 1 < y) :
    intervalPrimeCount x y < 2 * y / (Real.log y + twinSharpConstant) :=
  primeCounting_twin_sharp (by linarith) hy

theorem primeCounting_sub_global_sharp {x y : ℝ} (hx : 0 ≤ x) (hy : 1 < y) :
    (Nat.primeCounting ⌊x + y⌋₊ : ℝ) - (Nat.primeCounting ⌊x⌋₊ : ℝ) <
      2 * y / (Real.log y + globalSharpConstant) := by
  have hm := Nat.monotone_primeCounting (Nat.floor_mono (show x ≤ x + y by linarith))
  simpa only [intervalPrimeCount, Nat.cast_sub hm] using primeCounting_global_sharp hx hy

theorem primeCounting_sub_shifted13_sharp {x y : ℝ} (hx : 13 ≤ x) (hy : 1 < y) :
    (Nat.primeCounting ⌊x + y⌋₊ : ℝ) - (Nat.primeCounting ⌊x⌋₊ : ℝ) <
      2 * y / (Real.log y + twinSharpConstant) := by
  have hm := Nat.monotone_primeCounting (Nat.floor_mono (show x ≤ x + y by linarith))
  simpa only [intervalPrimeCount, Nat.cast_sub hm] using primeCounting_shifted13_sharp hx hy

theorem primeInterval_card_global_sharp {x y : ℝ} (hx : 0 ≤ x) (hy : 1 < y) :
    ((primeInterval x y).card : ℝ) < 2 * y / (Real.log y + globalSharpConstant) := by
  rw [primeInterval_card_eq_primeCounting_sub hx (by linarith)]
  exact primeCounting_global_sharp hx hy

theorem primeInterval_card_shifted13_sharp {x y : ℝ} (hx : 13 ≤ x) (hy : 1 < y) :
    ((primeInterval x y).card : ℝ) < 2 * y / (Real.log y + twinSharpConstant) := by
  rw [primeInterval_card_eq_primeCounting_sub (by linarith) (by linarith)]
  exact primeCounting_shifted13_sharp hx hy

end BrunTitchmarsh
