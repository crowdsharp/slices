import BrunTitchmarsh.LogSeriesBounds
import BrunTitchmarsh.FixedPoint

/-! Integer-only lower witnesses for logarithms after power-of-two reduction. -/
namespace BrunTitchmarsh
open Finset

def logSeriesFloor (S a b N : ℕ) : ℕ :=
  ∑ k ∈ range N, roundDown S (2 * a ^ (2 * k + 1))
    ((2 * k + 1) * b ^ (2 * k + 1))

theorem logSeriesFloor_sound {S a b : ℕ} (hS : 0 < S) (hb : 0 < b) (N : ℕ) :
    (logSeriesFloor S a b N : ℝ) / S ≤ (logSeries ((a : ℚ) / b) N : ℚ) := by
  have h := sum_roundDown_sound (range N) (fun k => 2 * a ^ (2 * k + 1))
    (fun k => (2 * k + 1) * b ^ (2 * k + 1)) hS (by intros; positivity)
  apply h.trans_eq
  simp only [logSeries, Rat.cast_sum, Rat.cast_div, Rat.cast_mul, Rat.cast_pow,
    Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_add]
  apply sum_congr rfl
  intro k hk
  push_cast
  rw [div_pow, div_mul_eq_div_div]
  ring

def logNatLower (n k : ℕ) : ℕ :=
  k * 693147180559 + logSeriesFloor 1000000000000 (n - 2 ^ k) (n + 2 ^ k) 12

theorem log_ratio_power_two {n k : ℕ} (hk : 2 ^ k ≤ n) :
    Real.log n = k * Real.log 2 +
      Real.log ((1 + (((n - 2 ^ k : ℕ) : ℚ) / (n + 2 ^ k) : ℚ)) /
        (1 - (((n - 2 ^ k : ℕ) : ℚ) / (n + 2 ^ k) : ℚ)) : ℝ) := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hn : (0 : ℝ) < n := lt_of_lt_of_le hpow (by exact_mod_cast hk)
  have hden : (n : ℝ) + 2 ^ k ≠ 0 := by positivity
  have hratio : ((1 + (((n - 2 ^ k : ℕ) : ℚ) / (n + 2 ^ k) : ℚ)) /
      (1 - (((n - 2 ^ k : ℕ) : ℚ) / (n + 2 ^ k) : ℚ)) : ℝ) =
      (n : ℝ) / (2 : ℝ) ^ k := by
    push_cast [Nat.cast_sub hk]
    field_simp
    ring
  rw [hratio, Real.log_div (ne_of_gt hn) (ne_of_gt hpow), Real.log_pow]
  ring

theorem logNatLower_sound {n k : ℕ} (hk : 2 ^ k ≤ n) :
    (logNatLower n k : ℝ) / 1000000000000 ≤ Real.log n := by
  have hpos : 0 < 2 ^ k := by positivity
  have hb : 0 < n + 2 ^ k := by omega
  have hab : n - 2 ^ k < n + 2 ^ k := by omega
  have hq0 : (0 : ℚ) ≤ (n - 2 ^ k : ℕ) / (n + 2 ^ k) := by positivity
  have hq1 : ((n - 2 ^ k : ℕ) : ℚ) / (n + 2 ^ k) < 1 := by
    apply (div_lt_one (by exact_mod_cast hb)).mpr
    exact_mod_cast hab
  have hf := logSeriesFloor_sound (S := 1000000000000)
    (a := n - 2 ^ k) (by norm_num) hb 12
  have hl := (logSeries_bounds hq0 hq1 12).1
  simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] at hf
  rw [log_ratio_power_two hk]
  unfold logNatLower
  push_cast
  have ht := mul_le_mul_of_nonneg_left log_two_lower (Nat.cast_nonneg k)
  calc
    _ = (k : ℝ) * (693147180559 / 1000000000000 : ℝ) +
        (logSeriesFloor 1000000000000 (n - 2 ^ k) (n + 2 ^ k) 12 : ℝ) /
          1000000000000 := by ring
    _ ≤ _ := by
      simpa only [Rat.cast_div, Rat.cast_add, Rat.cast_sub, Rat.cast_one, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat,
        Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] using add_le_add ht (hf.trans hl)

/-- A bounded range-reduction table, avoiding evaluation of recursive logarithms.
For n≥2048 the final branch remains a sound (possibly less accurate) reduction. -/
def certificateLogExponent (n : ℕ) : ℕ :=
  if n < 2 then 0 else if n < 4 then 1 else if n < 8 then 2 else
  if n < 16 then 3 else if n < 32 then 4 else if n < 64 then 5 else
  if n < 128 then 6 else if n < 256 then 7 else if n < 512 then 8 else
  if n < 1024 then 9 else if n < 2048 then 10 else 11

set_option maxHeartbeats 2000000 in
theorem certificateLogExponent_sound {n : ℕ} (hn : 0 < n) :
    2 ^ certificateLogExponent n ≤ n := by
  unfold certificateLogExponent
  split_ifs <;> norm_num <;> omega

theorem logNatLower_certificate_sound {n : ℕ} (hn : 0 < n) :
    (logNatLower n (certificateLogExponent n) : ℝ) / 1000000000000 ≤ Real.log n :=
  logNatLower_sound (certificateLogExponent_sound hn)

end BrunTitchmarsh
