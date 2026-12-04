import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact finite logarithm bounds with a geometric remainder. -/
namespace BrunTitchmarsh
open Finset

def logSeries (q : ℚ) (N : ℕ) : ℚ :=
  ∑ k ∈ range N, 2 * q ^ (2 * k + 1) / (2 * k + 1)

def logSeriesError (q : ℚ) (N : ℕ) : ℚ :=
  2 * q ^ (2 * N + 1) / (1 - q ^ 2)

theorem logSeries_bounds {q : ℚ} (hq : 0 ≤ q) (hq1 : q < 1) (N : ℕ) :
    (logSeries q N : ℝ) ≤ Real.log ((1 + (q : ℝ)) / (1 - q)) ∧
    Real.log ((1 + (q : ℝ)) / (1 - q)) ≤ (logSeries q N + logSeriesError q N : ℚ) := by
  have hqR : (0 : ℝ) ≤ q := by exact_mod_cast hq
  have hqR1 : (q : ℝ) < 1 := by exact_mod_cast hq1
  have hsum := Real.hasSum_log_sub_log_of_abs_lt_one
    (x := (q : ℝ)) (by rwa [abs_of_nonneg hqR])
  have heq : Real.log (1 + (q : ℝ)) - Real.log (1 - q) =
      Real.log ((1 + (q : ℝ)) / (1 - q)) :=
    (Real.log_div (by linarith) (by linarith)).symm
  rw [heq] at hsum
  let f : ℕ → ℝ := fun k => 2 * (1 / (2 * k + 1)) * (q : ℝ) ^ (2 * k + 1)
  have hcast : (logSeries q N : ℝ) = ∑ k ∈ range N, f k := by
    simp only [logSeries, Rat.cast_sum, Rat.cast_div, Rat.cast_mul, Rat.cast_pow,
      Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_add]
    apply sum_congr rfl
    intro k hk
    dsimp [f]
    ring
  have hpos (k : ℕ) : 0 ≤ f k := by dsimp [f]; positivity
  constructor
  · rw [hcast]
    exact sum_le_hasSum (range N) (fun k _ => hpos k) hsum
  · have hgeom := hasSum_geometric_of_lt_one (sq_nonneg (q : ℝ))
      (show (q : ℝ) ^ 2 < 1 by nlinarith)
    have htail := hgeom.mul_left (2 * (q : ℝ) ^ (2 * N + 1))
    have hcomp (k : ℕ) : f (k + N) ≤
        (2 * (q : ℝ) ^ (2 * N + 1)) * ((q : ℝ) ^ 2) ^ k := by
      have hd : (1 : ℝ) ≤ 2 * ((k + N : ℕ) : ℝ) + 1 := by linarith [(show (0 : ℝ) ≤ (k + N : ℕ) from Nat.cast_nonneg _)]
      have hi : 1 / (2 * ((k + N : ℕ) : ℝ) + 1) ≤ 1 :=
        (div_le_one (by positivity)).mpr hd
      calc
        _ ≤ 2 * 1 * (q : ℝ) ^ (2 * (k + N) + 1) := by
          dsimp [f]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi (by norm_num))
            (pow_nonneg hqR _)
        _ = _ := by
          rw [show 2 * (k + N) + 1 = (2 * N + 1) + 2 * k by omega,
            pow_add, pow_mul]
          ring
    have hbound := hasSum_le hcomp ((hasSum_nat_add_iff' N).mpr hsum) htail
    rw [← hcast] at hbound
    have herr : ((logSeriesError q N : ℚ) : ℝ) =
        2 * (q : ℝ) ^ (2 * N + 1) * (1 - (q : ℝ) ^ 2)⁻¹ := by
      simp only [logSeriesError, Rat.cast_div, Rat.cast_mul, Rat.cast_pow,
        Rat.cast_sub, Rat.cast_one, Rat.cast_ofNat]
      rw [div_eq_mul_inv]
    push_cast
    rw [herr]
    linarith

theorem log_two_lower : (693147180559 / 1000000000000 : ℝ) ≤ Real.log 2 := by
  have h := (logSeries_bounds (q := 1 / 3) (by norm_num) (by norm_num) 16).1
  norm_num at h
  have hrat : (693147180559 / 1000000000000 : ℚ) ≤ logSeries (1 / 3) 16 := by norm_num [logSeries, logSeriesError, sum_range_succ]
  have hr : (693147180559 / 1000000000000 : ℝ) ≤ (logSeries (1 / 3) 16 : ℚ) := by
    convert (Rat.cast_le (K := ℝ)).mpr hrat using 1
    norm_num
  exact hr.trans h

theorem log_two_upper : Real.log 2 ≤ (693147180560 / 1000000000000 : ℝ) := by
  have h := (logSeries_bounds (q := 1 / 3) (by norm_num) (by norm_num) 16).2
  norm_num at h
  have hrat : logSeries (1 / 3) 16 + logSeriesError (1 / 3) 16 ≤
      (693147180560 / 1000000000000 : ℚ) := by norm_num [logSeries, logSeriesError, sum_range_succ]
  apply h.trans
  convert (Rat.cast_le (K := ℝ)).mpr hrat using 1 <;> norm_num

end BrunTitchmarsh
