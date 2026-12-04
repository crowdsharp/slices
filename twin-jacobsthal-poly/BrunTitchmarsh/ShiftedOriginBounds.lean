import BrunTitchmarsh.ShiftedOriginCertificates
import BrunTitchmarsh.SharpGlobalOptimality

/-! All-length bounds for x ≥ 3 and x ≥ 2, preserving every earlier statement. -/
namespace BrunTitchmarsh

theorem primeCounting_shifted3_sharp_small {x y : ℝ} (hx : 3 ≤ x)
    (hy : 1 < y) (h50 : y ≤ 50) :
    intervalPrimeCount x y < 2 * y / (Real.log y + twinSharpConstant) := by
  have hk := ceil_cell_index (N := 50) hy h50
  have hc := shifted3Envelope30_endpoint hk.1 hk.2
  have hcast : ((⌈y⌉₊ - 1 : ℕ) : ℝ) = (⌈y⌉₊ : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ ⌈y⌉₊), Nat.cast_one]
  apply primeCounting_constant_cell hc.1
    (show (0 : ℝ) < (⌈y⌉₊ - 1 : ℕ) by exact_mod_cast (show 0 < ⌈y⌉₊ - 1 by omega))
    (by rw [hcast]; exact ceil_cell_lower hy) hc.2.1
    (primeCounting_le_natShiftedEnvelope30 (b := 3) hx (by linarith)) hc.2.2
  have hlog := Real.log_pos hy
  have hC := twinSharpConstant_pos
  linarith

theorem primeCounting_shifted3_sharp {x y : ℝ} (hx : 3 ≤ x) (hy : 1 < y) :
    intervalPrimeCount x y < 2 * y / (Real.log y + twinSharpConstant) := by
  by_cases h50 : y ≤ 50
  · exact primeCounting_shifted3_sharp_small hx hy h50
  have hC : twinSharpConstant ≤ (131 / 100 : ℝ) := twinSharpConstant_le_131.trans (by norm_num)
  apply primeCounting_weaken_shift (by linarith) _ hC
    (primeCounting_131_all_lengths (by linarith) (by linarith))
  have hlog := Real.log_pos hy
  have hpos := twinSharpConstant_pos
  linarith

theorem primeCounting_sub_shifted3_sharp {x y : ℝ} (hx : 3 ≤ x) (hy : 1 < y) :
    (Nat.primeCounting ⌊x + y⌋₊ : ℝ) - (Nat.primeCounting ⌊x⌋₊ : ℝ) <
      2 * y / (Real.log y + twinSharpConstant) := by
  have hm := Nat.monotone_primeCounting (Nat.floor_mono (show x ≤ x + y by linarith))
  simpa only [intervalPrimeCount, Nat.cast_sub hm] using primeCounting_shifted3_sharp hx hy

theorem primeCounting_shifted2_sharp_small {x y : ℝ} (hx : 2 ≤ x)
    (hy : 1 < y) (h50 : y ≤ 50) :
    intervalPrimeCount x y < 2 * y / (Real.log y + tripleSharpConstant) := by
  have hk := ceil_cell_index (N := 50) hy h50
  have hc := shifted2Envelope30_endpoint hk.1 hk.2
  have hcast : ((⌈y⌉₊ - 1 : ℕ) : ℝ) = (⌈y⌉₊ : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ ⌈y⌉₊), Nat.cast_one]
  apply primeCounting_constant_cell hc.1
    (show (0 : ℝ) < (⌈y⌉₊ - 1 : ℕ) by exact_mod_cast (show 0 < ⌈y⌉₊ - 1 by omega))
    (by rw [hcast]; exact ceil_cell_lower hy) hc.2.1
    (primeCounting_le_natShiftedEnvelope30 (b := 2) hx (by linarith)) hc.2.2
  have hlog := Real.log_pos hy
  have hC := tripleSharpConstant_pos
  linarith

theorem primeCounting_shifted2_sharp {x y : ℝ} (hx : 2 ≤ x) (hy : 1 < y) :
    intervalPrimeCount x y < 2 * y / (Real.log y + tripleSharpConstant) := by
  by_cases h50 : y ≤ 50
  · exact primeCounting_shifted2_sharp_small hx hy h50
  have hC : tripleSharpConstant ≤ (131 / 100 : ℝ) := tripleSharpConstant_le_129.trans (by norm_num)
  apply primeCounting_weaken_shift (by linarith) _ hC
    (primeCounting_131_all_lengths (by linarith) (by linarith))
  have hlog := Real.log_pos hy
  have hpos := tripleSharpConstant_pos
  linarith

theorem primeCounting_sub_shifted2_sharp {x y : ℝ} (hx : 2 ≤ x) (hy : 1 < y) :
    (Nat.primeCounting ⌊x + y⌋₊ : ℝ) - (Nat.primeCounting ⌊x⌋₊ : ℝ) <
      2 * y / (Real.log y + tripleSharpConstant) := by
  have hm := Nat.monotone_primeCounting (Nat.floor_mono (show x ≤ x + y by linarith))
  simpa only [intervalPrimeCount, Nat.cast_sub hm] using primeCounting_shifted2_sharp hx hy

theorem shifted3_infimum_eq : sharpShiftInfimum 3 = twinSharpConstant := by
  apply shifted_infimum_eq_of_twin_bound (p := 5) (by decide) (by decide) (by norm_num)
  exact fun x y _ hx hy => primeCounting_shifted3_sharp hx hy

end BrunTitchmarsh
