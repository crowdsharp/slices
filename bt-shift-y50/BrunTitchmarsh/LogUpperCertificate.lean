import BrunTitchmarsh.LogFixedPoint

/-! Reusable rational upper logarithm witnesses with explicit range reduction. -/
namespace BrunTitchmarsh

def logNatUpper (n k N : ℕ) : ℚ :=
  k * (693147180560 / 1000000000000) +
    logSeries (((n - 2^k : ℕ) : ℚ) / (n + 2^k)) N +
    logSeriesError (((n - 2^k : ℕ) : ℚ) / (n + 2^k)) N

theorem logNatUpper_sound {n k : ℕ} (hk : 2^k ≤ n) (N : ℕ) :
    Real.log n ≤ (logNatUpper n k N : ℝ) := by
  have hpos : 0 < 2^k := by positivity
  have hb : 0 < n + 2^k := by omega
  have hab : n - 2^k < n + 2^k := by omega
  have hq0 : (0 : ℚ) ≤ (n - 2^k : ℕ) / (n + 2^k) := by positivity
  have hq1 : ((n - 2^k : ℕ) : ℚ) / (n + 2^k) < 1 := by
    apply (div_lt_one (by exact_mod_cast hb)).mpr
    exact_mod_cast hab
  have hl := (logSeries_bounds hq0 hq1 N).2
  have ht := mul_le_mul_of_nonneg_left log_two_upper (Nat.cast_nonneg k)
  rw [log_ratio_power_two hk]
  unfold logNatUpper
  push_cast at hl ⊢
  convert add_le_add ht hl using 1
  ring

theorem logNatUpper_certificate {n k N : ℕ} {R : ℚ} (hk : 2^k ≤ n)
    (hR : logNatUpper n k N ≤ R) : Real.log n ≤ (R : ℝ) :=
  (logNatUpper_sound hk N).trans ((Rat.cast_le (K := ℝ)).mpr hR)

end BrunTitchmarsh
