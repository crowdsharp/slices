import BrunTitchmarsh.SmallLengthCertificates

/-! Unconditional candidate inequalities on the complete small-length range. -/
namespace BrunTitchmarsh

theorem globalEnvelope30_endpoint {k : ℕ} (hk : 2 ≤ k) (h50 : k ≤ 50) :
    0 < (globalPrimeEnvelope 30 5 k : ℝ) ∧
    (globalPrimeEnvelope 30 5 k : ℝ) ≤ 2 * (k - 1 : ℕ) ∧
    globalSharpConstant ≤ 2 * (k - 1 : ℕ) / (globalPrimeEnvelope 30 5 k : ℝ) -
      Real.log (k - 1 : ℕ) := by
  have hc := globalEnvelope30_small_certificate ⟨k, by omega⟩ hk
  refine ⟨by exact_mod_cast hc.1, by exact_mod_cast hc.2.1, ?_⟩
  by_cases he : k = 6
  · subst k
    norm_num [globalEnvelope30_six, globalSharpConstant]
  · have hr : (9 / 10 : ℝ) ≤ 2 * (k - 1 : ℕ) / (globalPrimeEnvelope 30 5 k : ℝ) -
        (smallLogUpper (k - 1) : ℝ) := by
      simpa only [Rat.cast_div, Rat.cast_sub, Rat.cast_mul, Rat.cast_natCast, Rat.cast_ofNat]
        using (Rat.cast_le (K := ℝ)).mpr (hc.2.2 he)
    have hl := smallLogUpper_sound (n := k - 1) (by omega)
    have hC := globalSharpConstant_le_nine_tenths
    linarith

theorem primeCounting_global_sharp_small {x y : ℝ} (hx : 0 ≤ x)
    (hy : 1 < y) (h50 : y ≤ 50) :
    intervalPrimeCount x y < 2 * y / (Real.log y + globalSharpConstant) := by
  have hk := ceil_cell_index (N := 50) hy h50
  have hc := globalEnvelope30_endpoint hk.1 hk.2
  have hcast : ((⌈y⌉₊ - 1 : ℕ) : ℝ) = (⌈y⌉₊ : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ ⌈y⌉₊), Nat.cast_one]
  apply primeCounting_constant_cell hc.1
    (show (0 : ℝ) < (⌈y⌉₊ - 1 : ℕ) by exact_mod_cast (show 0 < ⌈y⌉₊ - 1 by omega))
    (by rw [hcast]; exact ceil_cell_lower hy) hc.2.1
    (primeCounting_le_globalEnvelope30 hx (by linarith)) hc.2.2
  have hlog := Real.log_pos hy
  have hC := globalSharpConstant_pos
  linarith

end BrunTitchmarsh
