import BrunTitchmarsh.LogFixedPoint
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-! A numerical Euler-constant lower bound from H_5000 - log 5001. -/
namespace BrunTitchmarsh
open Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def harmonicFloor (S N : ℕ) : ℕ := ∑ i ∈ range N, S / (i + 1)

theorem harmonicFloor_sound {S : ℕ} (hS : 0 < S) (N : ℕ) :
    (harmonicFloor S N : ℝ) / S ≤ (harmonic N : ℝ) := by
  have h := sum_roundDown_sound (range N) (fun _ => 1) (fun i => i + 1)
    hS (by intro i hi; exact Nat.succ_pos i)
  simpa only [roundDown, mul_one, harmonicFloor, harmonic, Rat.cast_sum,
    Rat.cast_inv, Rat.cast_natCast, Nat.cast_one, one_div] using h

theorem harmonicFloor_5000 : harmonicFloor 1000000000000 5000 = 9094508850640 := by
  decide

theorem log_5001_upper : Real.log 5001 ≤ (8517393171420 / 1000000000000 : ℝ) := by
  have heq := log_ratio_power_two (n := 5001) (k := 12) (by decide)
  norm_num at heq
  have hs := (logSeries_bounds (q := 905 / 9097) (by norm_num) (by norm_num) 12).2
  norm_num at hs
  have hrat : (12 : ℚ) * (693147180560 / 1000000000000) +
      logSeries (905 / 9097) 12 + logSeriesError (905 / 9097) 12 ≤
      8517393171420 / 1000000000000 := by
    norm_num [logSeries, logSeriesError, sum_range_succ]
  have hr := (Rat.cast_le (K := ℝ)).mpr hrat
  push_cast at hr
  have ht := log_two_upper
  rw [heq]
  linarith

theorem eulerGamma_lower : (577115679220 / 1000000000000 : ℝ) ≤
    Real.eulerMascheroniConstant := by
  have hh := harmonicFloor_sound (S := 1000000000000) (by norm_num) 5000
  rw [harmonicFloor_5000] at hh
  norm_num only [Nat.cast_ofNat] at hh
  have hgamma := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant 5000
  norm_num only [Real.eulerMascheroniSeq, Nat.cast_ofNat] at hgamma
  have hlog := log_5001_upper
  linarith

end BrunTitchmarsh
