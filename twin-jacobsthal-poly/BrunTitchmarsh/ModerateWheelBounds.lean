import BrunTitchmarsh.ModerateWheelCertificates
import BrunTitchmarsh.WheelDivisors

/-! The stronger manuscript constant on the complete first moderate-length block. -/
namespace BrunTitchmarsh

theorem moderateEnvelope210_endpoint {k : ℕ} (hk : 51 ≤ k) (h200 : k ≤ 200) :
    ∃ B : ℕ, globalPrimeEnvelope 210 7 k ≤ B ∧ 0 < B ∧ B ≤ 2 * (k - 1) ∧
      (969 / 400 : ℝ) ≤ 2 * (k - 1 : ℕ) / (B : ℝ) - Real.log (k - 1 : ℕ) := by
  let i : Fin 150 := ⟨k - 51, by omega⟩
  have hi : i.val + 51 = k := by dsimp [i]; omega
  have hi' : i.val + 50 = k - 1 := by omega
  have hb := moderateEnvelope210_bound i
  have hc := moderateWheel210_numeric i
  rw [hi] at hb
  rw [hi'] at hc
  refine ⟨moderateGlobalCounts210[i.val]!, hb, hc.1, hc.2.1, ?_⟩
  have hr : (969 / 400 : ℝ) ≤ 2 * (k - 1 : ℕ) /
      (moderateGlobalCounts210[i.val]! : ℝ) - (smallLogUpper (k - 1) : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_sub, Rat.cast_mul, Rat.cast_natCast, Rat.cast_ofNat]
      using (Rat.cast_le (K := ℝ)).mpr hc.2.2
  have hl := smallLogUpper_sound (n := k - 1) (by omega)
  linarith

theorem primeCounting_24225_50_200 {x y : ℝ} (hx : 0 ≤ x)
    (hy : 50 < y) (h200 : y ≤ 200) :
    intervalPrimeCount x y < 2 * y / (Real.log y + 969 / 400) := by
  have hk200 : ⌈y⌉₊ ≤ 200 := Nat.ceil_le.mpr h200
  have hk51 : 51 ≤ ⌈y⌉₊ := by
    have ht := Nat.le_ceil y
    have h : (50 : ℝ) < ⌈y⌉₊ := lt_of_lt_of_le hy ht
    have hn : 50 < ⌈y⌉₊ := by exact_mod_cast h
    omega
  obtain ⟨B, henv, hB, hreg, hc⟩ := moderateEnvelope210_endpoint hk51 hk200
  have hP := primeCounting_le_globalEnvelope (Q := 210) (r := 7)
    (by norm_num) prime_factors_210_le hx (by linarith : 0 ≤ y)
  have henvR : (globalPrimeEnvelope 210 7 ⌈y⌉₊ : ℝ) ≤ B := by exact_mod_cast henv
  have hcast : ((⌈y⌉₊ - 1 : ℕ) : ℝ) = (⌈y⌉₊ : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ ⌈y⌉₊), Nat.cast_one]
  apply primeCounting_constant_cell (B := B) (l := (⌈y⌉₊ - 1 : ℕ))
    (by exact_mod_cast hB) (by rw [hcast]; have := Nat.le_ceil y; linarith)
    (by rw [hcast]; exact ceil_cell_lower (by linarith))
    (by exact_mod_cast hreg) (hP.trans henvR) hc
  have hl := Real.log_nonneg (by linarith : 1 ≤ y)
  linarith

end BrunTitchmarsh
