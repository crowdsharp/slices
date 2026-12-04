import BrunTitchmarsh.SmallPrimeEnvelope
import BrunTitchmarsh.ConstantCountCell

/-! Exact rational certificates for 1<y≤50. Integer envelope tables use `decide`; rational inequalities use `norm_num`. -/
namespace BrunTitchmarsh

def smallLogUpper (n : ℕ) : ℚ := logNatUpper n (certificateLogExponent n) 6

theorem smallLogUpper_sound {n : ℕ} (hn : 0 < n) :
    Real.log n ≤ (smallLogUpper n : ℝ) :=
  logNatUpper_sound (certificateLogExponent_sound hn) 6

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def smallGlobalCounts : List ℕ := [0, 1, 2, 2, 3, 3, 4, 4, 4, 4, 5, 5, 6, 6, 6, 6, 7, 7, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 10, 10, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 13, 13, 14, 14, 14, 14, 15, 15, 15, 15, 15]

def smallShiftedCounts : List ℕ := [0, 1, 1, 2, 2, 2, 2, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 9, 9, 10, 10, 10, 10, 11, 11, 12, 12, 12, 12, 13, 13, 13, 13, 14, 14, 14, 14]

theorem smallGlobalCounts_sound (k : Fin 51) :
    globalPrimeEnvelope 30 5 k.val = smallGlobalCounts[k.val]! := by
  have h : ∀ k : Fin 51, globalPrimeEnvelope 30 5 k.val = smallGlobalCounts[k.val]! := by decide
  exact h k

theorem smallShiftedCounts_sound (k : Fin 51) :
    upperEnvelope 30 k.val = smallShiftedCounts[k.val]! := by
  have h : ∀ k : Fin 51, upperEnvelope 30 k.val = smallShiftedCounts[k.val]! := by decide
  exact h k

theorem globalEnvelope30_small_certificate : ∀ k : Fin 51, 2 ≤ k.val →
    0 < globalPrimeEnvelope 30 5 k.val ∧
    globalPrimeEnvelope 30 5 k.val ≤ 2 * (k.val - 1) ∧
    (k.val ≠ 6 → (9 / 10 : ℚ) ≤
      2 * (k.val - 1 : ℕ) / globalPrimeEnvelope 30 5 k.val - smallLogUpper (k.val - 1)) := by
  intro k hk
  rw [smallGlobalCounts_sound k]
  fin_cases k <;> norm_num [smallGlobalCounts, smallLogUpper, certificateLogExponent,
    logNatUpper, logSeries, logSeriesError, Finset.sum_range_succ] at hk ⊢

theorem upperEnvelope30_small_certificate : ∀ k : Fin 51, 2 ≤ k.val →
    0 < upperEnvelope 30 k.val ∧ upperEnvelope 30 k.val ≤ 2 * (k.val - 1) ∧
    (k.val ≠ 3 → (131 / 100 : ℚ) ≤
      2 * (k.val - 1 : ℕ) / upperEnvelope 30 k.val - smallLogUpper (k.val - 1)) := by
  intro k hk
  rw [smallShiftedCounts_sound k]
  fin_cases k <;> norm_num [smallShiftedCounts, smallLogUpper, certificateLogExponent,
    logNatUpper, logSeries, logSeriesError, Finset.sum_range_succ] at hk ⊢

theorem upperEnvelope30_moderate_certificate : ∀ k : Fin 51, 13 ≤ k.val →
    (463 / 200 : ℚ) ≤
      2 * (k.val - 1 : ℕ) / upperEnvelope 30 k.val - smallLogUpper (k.val - 1) := by
  intro k hk
  rw [smallShiftedCounts_sound k]
  fin_cases k <;> norm_num [smallShiftedCounts, smallLogUpper, certificateLogExponent,
    logNatUpper, logSeries, logSeriesError, Finset.sum_range_succ] at hk ⊢

theorem globalEnvelope30_six : globalPrimeEnvelope 30 5 6 = 4 := by decide

theorem upperEnvelope30_three : upperEnvelope 30 3 = 2 := by decide

theorem globalSharpConstant_le_nine_tenths : globalSharpConstant ≤ 9 / 10 := by
  have h := logNatLower_sound (n := 5) (k := 2) (by norm_num)
  have hv : 1600000000000 ≤ logNatLower 5 2 := by decide
  have hvR : (1600000000000 : ℝ) ≤ logNatLower 5 2 := by exact_mod_cast hv
  unfold globalSharpConstant
  linarith

theorem twinSharpConstant_le_131 : twinSharpConstant ≤ 131 / 100 := by
  have h := log_two_lower
  unfold twinSharpConstant
  linarith

end BrunTitchmarsh
