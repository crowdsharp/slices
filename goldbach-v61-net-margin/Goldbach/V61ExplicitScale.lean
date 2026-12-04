import TwinBrunSieve.RationalLogCertificates

noncomputable section
namespace Goldbach
namespace ExplicitP2P3
open TwinBrunSieve

/-- The level and intermediate Buchstab floor used in Theorem 1.5. -/
def level (M : ℝ) : ℝ := M / (25000000 * Real.log (Real.log M))

def theta (M : ℝ) : ℝ := Real.log (level M) / Real.log M

def rootRatio (M : ℝ) : ℝ := (34 / 5) * theta M

def buchstabFloor (M : ℝ) : ℝ := (M ^ (1 / (34 / 5) : ℝ)) ^ (1 / 4 : ℝ)

private theorem log_ten_ge : (2.3 : ℝ) ≤ Real.log 10 := by
  have h := rational_log_certificate (x := 10) (q := 5 / 4)
    (lo := 23 / 10) (hi := 231 / 100) 3 10
    (by norm_num) (by norm_num [abs_div]) (by norm_num)
    (by norm_num [scaledLogApprox, scaledLogError, rationalLogTwo, rationalLogApprox,
      rationalLogError, Finset.sum_range_succ, abs_div])
    (by norm_num [scaledLogApprox, scaledLogError, rationalLogTwo, rationalLogApprox,
      rationalLogError, Finset.sum_range_succ, abs_div])
  convert h.1 using 2 <;> norm_num

theorem log_ge_at_threshold {M : ℝ} (hM : 10 ^ 2300 ≤ M) : 5290 ≤ Real.log M := by
  have h := Real.log_le_log (by positivity : (0 : ℝ) < 10 ^ 2300) hM
  rw [Real.log_pow] at h
  norm_num only [Nat.cast_ofNat] at h
  linarith only [h, log_ten_ge]

private theorem log_le_tangent {x a : ℝ} (hx : 0 < x) (ha : 0 < a) :
    Real.log x ≤ Real.log a + x / a - 1 := by
  have he := Real.log_le_sub_one_of_pos (div_pos hx ha)
  rw [Real.log_div hx.ne' ha.ne'] at he
  linarith only [he]

private theorem log_le_of_coarse_power {x : ℝ} (hx : 0 < x) (k : ℕ)
    (h : x ≤ (2.7 : ℝ) ^ k) : Real.log x ≤ k := by
  apply (Real.log_le_iff_le_exp hx).mpr
  have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7)
    (by linarith only [Real.exp_one_gt_d9] : (2.7 : ℝ) ≤ Real.exp 1) k
  rw [← Real.exp_nat_mul, mul_one] at hpow
  exact h.trans hpow

/-- A uniform lower bound at the printed level, including the iterated log in
the denominator of the level. This implies both displayed lower thresholds. -/
theorem theta_ge_at_threshold {M : ℝ} (hM : 10 ^ 2300 ≤ M) : 0.996 ≤ theta M := by
  let L := Real.log M
  have hL : 5290 ≤ L := log_ge_at_threshold hM
  have hL0 : 0 < L := by linarith only [hL]
  have hL1 : 1 < L := by linarith only [hL]
  have hM0 : 0 < M := (by positivity : (0 : ℝ) < 10 ^ 2300).trans_le hM
  have hlogL : 0 < Real.log L := Real.log_pos hL1
  have h18 : Real.log 25000000 ≤ (18 : ℝ) :=
    log_le_of_coarse_power (by norm_num) 18 (by norm_num)
  have h9 : Real.log 5290 ≤ (9 : ℝ) := log_le_of_coarse_power (by norm_num) 9 (by norm_num)
  have h3 : Real.log 9 ≤ (3 : ℝ) := log_le_of_coarse_power (by norm_num) 3 (by norm_num)
  have ht₁ := log_le_tangent hL0 (by norm_num : (0 : ℝ) < 5290)
  have ht₂ := log_le_tangent hlogL (by norm_num : (0 : ℝ) < 9)
  have hcost : Real.log 25000000 + Real.log (Real.log L) ≤ 0.004 * L := by
    linarith only [h18, h9, h3, ht₁, ht₂, hL]
  unfold theta level
  rw [Real.log_div hM0.ne' (mul_pos (by norm_num) hlogL).ne',
    Real.log_mul (by norm_num) hlogL.ne']
  change (0.996 : ℝ) ≤ (L - (Real.log 25000000 + Real.log (Real.log L))) / L
  apply (le_div_iff₀ hL0).mpr
  linarith only [hcost]

theorem root_ratio_ge_at_threshold {M : ℝ} (hM : 10 ^ 2300 ≤ M) : 6.7671 ≤ rootRatio M := by
  have h := mul_le_mul_of_nonneg_left (theta_ge_at_threshold hM) (by norm_num : (0 : ℝ) ≤ 34 / 5)
  unfold rootRatio
  linarith only [h]

private theorem lower_floor_at_threshold {M : ℝ} (hM : 10 ^ 2300 ≤ M) :
    (10 : ℝ) ^ (84.55 : ℝ) ≤ buchstabFloor M := by
  have hM0 : 0 ≤ M := (by positivity : (0 : ℝ) ≤ 10 ^ 2300).trans hM
  unfold buchstabFloor
  rw [← Real.rpow_mul hM0]
  have hpow : ((10 : ℝ) ^ (2300 : ℕ)) ^ ((1 / (34 / 5)) * (1 / 4) : ℝ) =
      (10 : ℝ) ^ ((2300 : ℝ) * ((1 / (34 / 5)) * (1 / 4)) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10)]
    norm_num
  calc
    _ ≤ (10 : ℝ) ^ ((2300 : ℝ) * ((1 / (34 / 5)) * (1 / 4)) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    _ = ((10 : ℝ) ^ (2300 : ℕ)) ^ ((1 / (34 / 5)) * (1 / 4) : ℝ) := hpow.symm
    _ ≤ _ := Real.rpow_le_rpow (by positivity) hM (by norm_num)

theorem missing_prime_defect_at_threshold {M : ℝ} (hM : 10 ^ 2300 ≤ M) :
    2 * Real.log M / (buchstabFloor M * Real.log (buchstabFloor M)) < 1 / 10 ^ 79 := by
  have hM0 : 0 < M := (by positivity : (0 : ℝ) < 10 ^ 2300).trans_le hM
  have hL : 0 < Real.log M := by linarith only [log_ge_at_threshold hM]
  have hZ : 0 < buchstabFloor M :=
    Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hM0 _) _
  have hlogZ : Real.log (buchstabFloor M) = Real.log M / 27.2 := by
    unfold buchstabFloor
    rw [Real.log_rpow (Real.rpow_pos_of_pos hM0 _), Real.log_rpow hM0]
    ring
  have hfloor : (10 : ℝ) ^ (84 : ℕ) ≤ buchstabFloor M := by
    rw [← Real.rpow_natCast]
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)).trans
      (lower_floor_at_threshold hM)
  rw [hlogZ, show 2 * Real.log M / (buchstabFloor M * (Real.log M / 27.2)) =
    54.4 / buchstabFloor M by field_simp [hZ.ne', hL.ne']; ring]
  exact (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 54.4) (by positivity) hfloor).trans_lt
    (by norm_num)

/-- What the four outward values displayed in the manuscript imply arithmetically. -/
theorem displayed_net_margin (f a b r : ℝ)
    (hf : 0.96803 ≤ f) (ha : a ≤ 0.70102) (hb : b ≤ 0.26627) (hr : r ≤ 0.000173) :
    0.000567 ≤ f - a - b - r := by
  linarith only [hf, ha, hb, hr]

/-- Even with the unrounded density factor, the printed margin falls below
both output coefficients before deducting the window endpoints. -/
theorem rounded_margin_products :
    (0.00058 : ℚ) * ((34 / 5) ^ 2 * 2.497287) / 6 < 0.01118 ∧
    (0.00058 : ℚ) * ((34 / 5) ^ 2 * 2.497287) / 12 < 0.00559 := by
  norm_num

/-- A margin of 0.000581 covers both requested counting coefficients even
after deducting the stated orientation-dependent endpoints. -/
theorem sufficient_window_constants {M : ℝ} (hM : 10 ^ 2300 ≤ M) :
    0.01118 * M ≤ 0.000581 * 115.47 * ((M - 15) / 6) ∧
    0.00559 * M ≤ 0.000581 * 115.47 * ((M - 26) / 12) := by
  have h := (by norm_num : (10 : ℝ) ^ 6 ≤ 10 ^ 2300).trans hM
  constructor <;> linarith only [h]

end ExplicitP2P3
end Goldbach

