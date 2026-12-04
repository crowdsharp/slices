import BrunTitchmarsh.ShiftedPrimeEnvelope
import BrunTitchmarsh.SmallLengthPrimeBounds

/-! Kernel-checked restricted wheel-30 tables and endpoint constants. -/
namespace BrunTitchmarsh
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable def tripleSharpConstant : ℝ := 8 / 3 - 2 * Real.log 2

theorem tripleSharpConstant_pos : 0 < tripleSharpConstant := by
  have h := log_two_upper
  unfold tripleSharpConstant
  linarith

theorem tripleSharpConstant_le_129 : tripleSharpConstant ≤ 129 / 100 := by
  have h := log_two_lower
  unfold tripleSharpConstant
  linarith

def shifted3SmallCounts : List ℕ := [0, 1, 1, 2, 2, 2, 2, 3, 3, 4, 4, 4, 4, 5, 5, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 8, 8, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 11, 11, 12, 12, 12, 12, 13, 13, 13, 13, 14, 14, 14, 14]

theorem shifted3SmallCounts_sound (k : Fin 51) :
    natShiftedPrimeEnvelope 30 5 3 k.val = shifted3SmallCounts[k.val]! := by
  have h : ∀ k : Fin 51, natShiftedPrimeEnvelope 30 5 3 k.val = shifted3SmallCounts[k.val]! := by decide
  exact h k

theorem shifted3Envelope30_certificate : ∀ k : Fin 51, 2 ≤ k.val →
    0 < natShiftedPrimeEnvelope 30 5 3 k.val ∧
    natShiftedPrimeEnvelope 30 5 3 k.val ≤ 2 * (k.val - 1) ∧
    (k.val ≠ 3 → (131 / 100 : ℚ) ≤
      2 * (k.val - 1 : ℕ) / natShiftedPrimeEnvelope 30 5 3 k.val - smallLogUpper (k.val - 1)) := by
  intro k hk
  rw [shifted3SmallCounts_sound k]
  fin_cases k <;> norm_num [shifted3SmallCounts, smallLogUpper, certificateLogExponent,
    logNatUpper, logSeries, logSeriesError, Finset.sum_range_succ] at hk ⊢

def shifted2SmallCounts : List ℕ := [0, 1, 1, 2, 2, 3, 3, 3, 3, 4, 4, 5, 5, 5, 5, 6, 6, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 9, 9, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 12, 12, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14]

theorem shifted2SmallCounts_sound (k : Fin 51) :
    natShiftedPrimeEnvelope 30 5 2 k.val = shifted2SmallCounts[k.val]! := by
  have h : ∀ k : Fin 51, natShiftedPrimeEnvelope 30 5 2 k.val = shifted2SmallCounts[k.val]! := by decide
  exact h k

theorem shifted2Envelope30_certificate : ∀ k : Fin 51, 2 ≤ k.val →
    0 < natShiftedPrimeEnvelope 30 5 2 k.val ∧
    natShiftedPrimeEnvelope 30 5 2 k.val ≤ 2 * (k.val - 1) ∧
    (k.val ≠ 5 → (129 / 100 : ℚ) ≤
      2 * (k.val - 1 : ℕ) / natShiftedPrimeEnvelope 30 5 2 k.val - smallLogUpper (k.val - 1)) := by
  intro k hk
  rw [shifted2SmallCounts_sound k]
  fin_cases k <;> norm_num [shifted2SmallCounts, smallLogUpper, certificateLogExponent,
    logNatUpper, logSeries, logSeriesError, Finset.sum_range_succ] at hk ⊢

theorem shifted3Envelope30_endpoint {k : ℕ} (hk : 2 ≤ k) (h50 : k ≤ 50) :
    0 < (natShiftedPrimeEnvelope 30 5 3 k : ℝ) ∧
    (natShiftedPrimeEnvelope 30 5 3 k : ℝ) ≤ 2 * (k - 1 : ℕ) ∧
    twinSharpConstant ≤ 2 * (k - 1 : ℕ) / (natShiftedPrimeEnvelope 30 5 3 k : ℝ) -
      Real.log (k - 1 : ℕ) := by
  have hc := shifted3Envelope30_certificate ⟨k, by omega⟩ hk
  refine ⟨by exact_mod_cast hc.1, by exact_mod_cast hc.2.1, ?_⟩
  by_cases he : k = 3
  · subst k
    rw [show natShiftedPrimeEnvelope 30 5 3 3 = 2 by decide]
    norm_num [twinSharpConstant]
  · have hr : (131 / 100 : ℝ) ≤ 2 * (k - 1 : ℕ) / (natShiftedPrimeEnvelope 30 5 3 k : ℝ) -
        (smallLogUpper (k - 1) : ℝ) := by
      simpa only [Rat.cast_div, Rat.cast_sub, Rat.cast_mul, Rat.cast_natCast, Rat.cast_ofNat]
        using (Rat.cast_le (K := ℝ)).mpr (hc.2.2 he)
    have hl := smallLogUpper_sound (n := k - 1) (by omega)
    have hC := twinSharpConstant_le_131
    linarith

theorem shifted2Envelope30_endpoint {k : ℕ} (hk : 2 ≤ k) (h50 : k ≤ 50) :
    0 < (natShiftedPrimeEnvelope 30 5 2 k : ℝ) ∧
    (natShiftedPrimeEnvelope 30 5 2 k : ℝ) ≤ 2 * (k - 1 : ℕ) ∧
    tripleSharpConstant ≤ 2 * (k - 1 : ℕ) / (natShiftedPrimeEnvelope 30 5 2 k : ℝ) -
      Real.log (k - 1 : ℕ) := by
  have hc := shifted2Envelope30_certificate ⟨k, by omega⟩ hk
  refine ⟨by exact_mod_cast hc.1, by exact_mod_cast hc.2.1, ?_⟩
  by_cases he : k = 5
  · subst k
    rw [show natShiftedPrimeEnvelope 30 5 2 5 = 3 by decide]
    have hlog : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]
      norm_num
    norm_num [tripleSharpConstant, hlog]
  · have hr : (129 / 100 : ℝ) ≤ 2 * (k - 1 : ℕ) / (natShiftedPrimeEnvelope 30 5 2 k : ℝ) -
        (smallLogUpper (k - 1) : ℝ) := by
      simpa only [Rat.cast_div, Rat.cast_sub, Rat.cast_mul, Rat.cast_natCast, Rat.cast_ofNat]
        using (Rat.cast_le (K := ℝ)).mpr (hc.2.2 he)
    have hl := smallLogUpper_sound (n := k - 1) (by omega)
    have hC := tripleSharpConstant_le_129
    linarith

end BrunTitchmarsh
