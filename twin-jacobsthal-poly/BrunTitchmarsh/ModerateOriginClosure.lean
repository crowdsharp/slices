import BrunTitchmarsh.ModerateOriginCounts
import BrunTitchmarsh.ModerateRung52
import BrunTitchmarsh.ModerateTransitionCells

/-! Split the origin explicitly, avoiding a uniform additive prime-count allowance. -/
namespace BrunTitchmarsh

theorem primeCounting_24225_far_14000_20000 {x y : ℝ} (hx : 52 ≤ x)
    (hyl : 14000 ≤ y) (hyu : y ≤ 20000) :
    intervalPrimeCount x y < 2 * y / (Real.log y + 969 / 400) := by
  have hlog0 : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  apply log_concave_envelope_cell (l := 14000) (u := 20000)
    (a := rungSlope 1514217485409) (b := rungError 1514217485409 13028434970831 0)
    (by norm_num [rungSlope]) (by norm_num [rungError]) (by norm_num) hyl hyu
    (by norm_num [rungSlope, rungError]) (by linarith)
    moderate_log_14000_upper moderate_log_20000_upper
    (by norm_num [rungSlope, rungError]) (by norm_num [rungSlope, rungError])
  exact primeCounting_rung52_far hx (by linarith)

theorem primeCounting_24225_far_20000_26000 {x y : ℝ} (hx : 70 ≤ x)
    (hyl : 20000 ≤ y) (hyu : y ≤ 26000) :
    intervalPrimeCount x y < 2 * y / (Real.log y + 969 / 400) := by
  have hlog0 : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  apply log_concave_envelope_cell (l := 20000) (u := 26000)
    (a := rungSlope 1582507815766) (b := rungError 1582507815766 17165015631552 0)
    (by norm_num [rungSlope]) (by norm_num [rungError]) (by norm_num) hyl hyu
    (by norm_num [rungSlope, rungError]) (by linarith)
    moderate_log_20000_upper bridge_log_26000_upper
    (by norm_num [rungSlope, rungError]) (by norm_num [rungSlope, rungError])
  convert primeCounting_sieve70 hx (by linarith : 0 ≤ y) using 1
  unfold rungSlope rungError
  ring

theorem primeCounting_24225_cell_14000_20000 {x y : ℝ}
    (hyl : 14000 < y) (hyu : y ≤ 20000) :
    intervalPrimeCount x y < 2 * y / (Real.log y + 969 / 400) := by
  by_cases hx : 52 ≤ x
  · exact primeCounting_24225_far_14000_20000 hx hyl.le hyu
  have hN : x + y ≤ (20052 : ℕ) := by norm_num; linarith
  have hP : intervalPrimeCount x y ≤ 2300 :=
    (intervalPrimeCount_le_count_at hN).trans (by exact_mod_cast primeCounting_20052_le)
  apply primeCounting_constant_cell (B := 2300) (l := 14000)
    (by norm_num) (by norm_num) hyl (by norm_num) hP
  · have hlog := moderate_log_14000_upper
    norm_num
    linarith
  · have hlog := Real.log_nonneg (by linarith : 1 ≤ y)
    linarith

theorem primeCounting_24225_cell_20000_26000 {x y : ℝ}
    (hyl : 20000 < y) (hyu : y ≤ 26000) :
    intervalPrimeCount x y < 2 * y / (Real.log y + 969 / 400) := by
  by_cases hx : 70 ≤ x
  · exact primeCounting_24225_far_20000_26000 hx hyl.le hyu
  have hN : x + y ≤ (26070 : ℕ) := by norm_num; linarith
  have hP : intervalPrimeCount x y ≤ 3000 :=
    (intervalPrimeCount_le_count_at hN).trans (by exact_mod_cast primeCounting_26070_le)
  apply primeCounting_constant_cell (B := 3000) (l := 20000)
    (by norm_num) (by norm_num) hyl (by norm_num) hP
  · have hlog := moderate_log_20000_upper
    norm_num
    linarith
  · have hlog := Real.log_nonneg (by linarith : 1 ≤ y)
    linarith

end BrunTitchmarsh
