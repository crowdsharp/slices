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

theorem upperEnvelope30_endpoint {k : ℕ} (hk : 2 ≤ k) (h50 : k ≤ 50) :
    0 < (upperEnvelope 30 k : ℝ) ∧
    (upperEnvelope 30 k : ℝ) ≤ 2 * (k - 1 : ℕ) ∧
    twinSharpConstant ≤ 2 * (k - 1 : ℕ) / (upperEnvelope 30 k : ℝ) -
      Real.log (k - 1 : ℕ) := by
  have hc := upperEnvelope30_small_certificate ⟨k, by omega⟩ hk
  refine ⟨by exact_mod_cast hc.1, by exact_mod_cast hc.2.1, ?_⟩
  by_cases he : k = 3
  · subst k
    norm_num [upperEnvelope30_three, twinSharpConstant]
  · have hr : (131 / 100 : ℝ) ≤ 2 * (k - 1 : ℕ) / (upperEnvelope 30 k : ℝ) -
        (smallLogUpper (k - 1) : ℝ) := by
      simpa only [Rat.cast_div, Rat.cast_sub, Rat.cast_mul, Rat.cast_natCast, Rat.cast_ofNat]
        using (Rat.cast_le (K := ℝ)).mpr (hc.2.2 he)
    have hl := smallLogUpper_sound (n := k - 1) (by omega)
    have hC := twinSharpConstant_le_131
    linarith

theorem upperEnvelope30_moderate_endpoint {k : ℕ} (hk : 13 ≤ k) (h50 : k ≤ 50) :
    (463 / 200 : ℝ) ≤ 2 * (k - 1 : ℕ) / (upperEnvelope 30 k : ℝ) -
      Real.log (k - 1 : ℕ) := by
  have hc := upperEnvelope30_moderate_certificate ⟨k, by omega⟩ hk
  have hr : (463 / 200 : ℝ) ≤ 2 * (k - 1 : ℕ) / (upperEnvelope 30 k : ℝ) -
      (smallLogUpper (k - 1) : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_sub, Rat.cast_mul, Rat.cast_natCast, Rat.cast_ofNat]
      using (Rat.cast_le (K := ℝ)).mpr hc
  have hl := smallLogUpper_sound (n := k - 1) (by omega)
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

theorem primeCounting_twin_sharp_small {x y : ℝ} (hx : 5 ≤ x)
    (hy : 1 < y) (h50 : y ≤ 50) :
    intervalPrimeCount x y < 2 * y / (Real.log y + twinSharpConstant) := by
  have hk := ceil_cell_index (N := 50) hy h50
  have hc := upperEnvelope30_endpoint hk.1 hk.2
  have hcast : ((⌈y⌉₊ - 1 : ℕ) : ℝ) = (⌈y⌉₊ : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ ⌈y⌉₊), Nat.cast_one]
  apply primeCounting_constant_cell hc.1
    (show (0 : ℝ) < (⌈y⌉₊ - 1 : ℕ) by exact_mod_cast (show 0 < ⌈y⌉₊ - 1 by omega))
    (by rw [hcast]; exact ceil_cell_lower hy) hc.2.1
    (primeCounting_le_upperEnvelope30 hx (by linarith)) hc.2.2
  have hlog := Real.log_pos hy
  have hC := twinSharpConstant_pos
  linarith

theorem primeCounting_shifted_2315_small {x y : ℝ} (hx : 5 ≤ x)
    (hy : 12 < y) (h50 : y ≤ 50) :
    intervalPrimeCount x y < 2 * y / (Real.log y + 463 / 200) := by
  have hk := ceil_cell_index (N := 50) (by linarith : 1 < y) h50
  have hk13 : 13 ≤ ⌈y⌉₊ := by
    have ht := Nat.le_ceil y
    have hh : (12 : ℝ) < ⌈y⌉₊ := lt_of_lt_of_le hy ht
    exact_mod_cast hh
  have hc := upperEnvelope30_endpoint hk.1 hk.2
  have hcast : ((⌈y⌉₊ - 1 : ℕ) : ℝ) = (⌈y⌉₊ : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ ⌈y⌉₊), Nat.cast_one]
  apply primeCounting_constant_cell hc.1
    (show (0 : ℝ) < (⌈y⌉₊ - 1 : ℕ) by exact_mod_cast (show 0 < ⌈y⌉₊ - 1 by omega))
    (by rw [hcast]; exact ceil_cell_lower (by linarith)) hc.2.1
    (primeCounting_le_upperEnvelope30 hx (by linarith)) (upperEnvelope30_moderate_endpoint hk13 hk.2)
  have hlog := Real.log_nonneg (by linarith : 1 ≤ y)
  linarith

theorem primeCounting_shifted13_sharp_small {x y : ℝ} (hx : 13 ≤ x)
    (hy : 1 < y) (h50 : y ≤ 50) :
    intervalPrimeCount x y < 2 * y / (Real.log y + twinSharpConstant) :=
  primeCounting_twin_sharp_small (by linarith) hy h50

theorem primeCounting_shifted13_2315_small {x y : ℝ} (hx : 13 ≤ x)
    (hy : 12 < y) (h50 : y ≤ 50) :
    intervalPrimeCount x y < 2 * y / (Real.log y + 463 / 200) :=
  primeCounting_shifted_2315_small (by linarith) hy h50

end BrunTitchmarsh
