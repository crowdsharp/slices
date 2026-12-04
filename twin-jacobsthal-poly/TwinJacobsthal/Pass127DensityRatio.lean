import TwinJacobsthal.Pass126MeshPrimeError
import TwinJacobsthal.Pass100VBoth

/-! Quantitative sieve-density ratios with a common Mertens constant.
The ratio fits the exact factor reserved in the stored mesh costs. -/
namespace TwinJacobsthal.Pass127
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 3000000

theorem mertens_normalized_ratio {x y η : ℝ} (hx : 1 < x) (hy : 1 < y)
    (heX : |Pass100Replay.primeReciprocalError x| ≤ η)
    (heY : |Pass100Replay.primeReciprocalError y| ≤ η) :
    mertensProduct x * Real.log x ≤
      Real.exp (2 * η + 1 / (x - 1)) * (mertensProduct y * Real.log y) := by
  have hu := Pass100Replay.mertensProduct_log_upper_of_prime_error hx (abs_le.mp heX).1
  have hl := Pass100Replay.mertensProduct_log_lower_of_prime_error hy (abs_le.mp heY).2
  have hm := mul_le_mul_of_nonneg_left hl (Real.exp_pos (2 * η + 1 / (x - 1))).le
  rw [← Real.exp_add] at hm
  have he : 2 * η + 1 / (x - 1) + (-Real.eulerMascheroniConstant - η) =
      -Real.eulerMascheroniConstant + η + 1 / (x - 1) := by ring
  rw [he] at hm
  exact hu.trans hm

theorem twin_partial_ratio {x y : ℝ} (hx : 200000 ≤ x) (hy : 3 < y) :
    twinPrimePartialProduct ⌈x⌉₊ ≤ (800000 / 799999 : ℝ) * twinPrimePartialProduct ⌈y⌉₊ := by
  have ht := (Pass100.V_twin_factor_200000 hx).1.2
  rw [sieveV_normalized_eq_twin_partial (by linarith : 3 < x)] at ht
  have hN : 3 ≤ ⌈y⌉₊ := by have h : (3 : ℕ) < ⌈y⌉₊ := Nat.lt_ceil.mpr hy; omega
  have hyT := (twinPrimeConstant_partial_bounds hN).2
  linarith only [ht, hyT]

theorem high_cutoff_size {x : ℝ} (hx : Real.exp 600000 + 1 ≤ x) :
    1000000001 ≤ x := by
  have he := Real.sum_le_exp_of_nonneg (x := (600000 : ℝ)) (by norm_num) 3
  norm_num [Finset.sum_range_succ, Nat.factorial] at he
  linarith

theorem high_cutoff_error {x : ℝ} (hx : Real.exp 600000 + 1 ≤ x) :
    |Pass100Replay.primeReciprocalError x| ≤ (104 / 125 : ℝ) / 600000 := by
  have h := Pass126.reciprocal_error_after (by norm_num : (100 : ℝ) ≤ 600000) hx
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
  linarith

theorem mertens_square_ratio_large {x y : ℝ}
    (hx : Real.exp 600000 + 1 ≤ x) (hy : Real.exp 600000 + 1 ≤ y) :
    (mertensProduct x * Real.log x)^2 ≤
      (500000 / 499997 : ℝ) * (mertensProduct y * Real.log y)^2 := by
  have hxn := high_cutoff_size hx
  have hyn := high_cutoff_size hy
  have hr := mertens_normalized_ratio (by linarith : 1 < x) (by linarith : 1 < y)
    (high_cutoff_error hx) (high_cutoff_error hy)
  have hx0 := (Pass100Replay.mertensProduct_log_pos (by linarith : 1 < x)).le
  have hy0 := (Pass100Replay.mertensProduct_log_pos (by linarith : 1 < y)).le
  have hs := pow_le_pow_left₀ hx0 hr 2
  rw [mul_pow (Real.exp _) _, sq (Real.exp _), ← Real.exp_add] at hs
  have hsmall := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1000000000)
    (show (1000000000 : ℝ) ≤ x - 1 by linarith)
  have harg : (2 * ((104 / 125 : ℝ) / 600000) + 1 / (x - 1)) +
      (2 * ((104 / 125 : ℝ) / 600000) + 1 / (x - 1)) ≤ 6 / 1000000 := by
    linarith only [hsmall]
  have he := (Real.exp_le_exp.mpr harg).trans
    (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num))
  have hq : Real.exp ((2 * ((104 / 125 : ℝ) / 600000) + 1 / (x - 1)) +
      (2 * ((104 / 125 : ℝ) / 600000) + 1 / (x - 1))) ≤ 500000 / 499997 := by
    norm_num at he ⊢
    exact he
  exact hs.trans (mul_le_mul_of_nonneg_right hq (sq_nonneg _))

theorem normalized_density_ratio_large {x y : ℝ}
    (hx : Real.exp 600000 + 1 ≤ x) (hy : Real.exp 600000 + 1 ≤ y) :
    sieveV x * (Real.log x)^2 ≤
      (125001 / 125000 : ℝ) * (sieveV y * (Real.log y)^2) := by
  have hxn := high_cutoff_size hx
  have hyn := high_cutoff_size hy
  have ht := twin_partial_ratio (by linarith : 200000 ≤ x) (by linarith : 3 < y)
  have hm := mertens_square_ratio_large hx hy
  have hb := mul_le_mul ht hm (sq_nonneg _) (by
    have := twinPrimePartialProduct_pos ⌈y⌉₊
    positivity : 0 ≤ (800000 / 799999 : ℝ) * twinPrimePartialProduct ⌈y⌉₊)
  have hc := mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℝ) ≤ 12)
  have hxV : sieveV x * (Real.log x)^2 =
      12 * (twinPrimePartialProduct ⌈x⌉₊ * (mertensProduct x * Real.log x)^2) := by
    rw [sieveV_factorization (by linarith : 3 < x)]
    ring
  have hyV : 12 * (((800000 / 799999 : ℝ) * twinPrimePartialProduct ⌈y⌉₊) *
      ((500000 / 499997 : ℝ) * (mertensProduct y * Real.log y)^2)) =
      ((800000 / 799999 : ℝ) * (500000 / 499997)) * (sieveV y * (Real.log y)^2) := by
    rw [sieveV_factorization (by linarith : 3 < y)]
    ring
  rw [← hxV, hyV] at hc
  exact hc.trans (mul_le_mul_of_nonneg_right (by norm_num)
    (mul_nonneg (sieveV_pos y).le (sq_nonneg _)))

theorem density_ratio_large {x y : ℝ}
    (hx : Real.exp 600000 + 1 ≤ x) (hy : Real.exp 600000 + 1 ≤ y) :
    sieveV x / sieveV y ≤ (125001 / 125000 : ℝ) * (Real.log y / Real.log x)^2 := by
  have hn := high_cutoff_size hx
  have hl : 0 < Real.log x := Real.log_pos (by linarith)
  apply (div_le_iff₀ (sieveV_pos y)).mpr
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hl)
  have h := normalized_density_ratio_large hx hy
  convert h using 1
  field_simp
  <;> ring

end
end TwinJacobsthal.Pass127
