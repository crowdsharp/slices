import TwinJacobsthal.RationalLogUpper
import Mathlib.Data.Complex.ExponentialBounds

open scoped BigOperators
namespace TwinJacobsthal
noncomputable section
set_option maxHeartbeats 0

/-- A rational logarithm upper bound, with the argument scaled by a power of two. -/
def rationalLogUpperPrecise (n k m : ℕ) : ℚ :=
  let x : ℚ := 1-(n:ℚ)/2^k
  k*(6931471808/10000000000 : ℚ)-
    (∑ i ∈ Finset.range m, x^(i+1)/(i+1))+x^(m+1)/(1-x)

def rationalLogLowerPrecise (n k m : ℕ) : ℚ :=
  let x : ℚ := 1-(n:ℚ)/2^k
  k*(6931471803/10000000000 : ℚ)-
    (∑ i ∈ Finset.range m, x^(i+1)/(i+1))-x^(m+1)/(1-x)

theorem log_le_rationalLogUpperPrecise {n k m : ℕ} (hn : 0<n) (hk : n≤2^k) :
    Real.log (n:ℝ)≤(rationalLogUpperPrecise n k m : ℝ) := by
  let x : ℝ := 1-(n:ℝ)/(2:ℝ)^k
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have hpow : 0<(2:ℝ)^k := by positivity
  have hk' : (n:ℝ)≤(2:ℝ)^k := by exact_mod_cast hk
  have hx0 : 0≤x := by dsimp [x]; exact sub_nonneg.mpr ((div_le_one hpow).mpr hk')
  have hx1 : x<1 := by dsimp [x]; have := div_pos hn' hpow; linarith
  have h := Real.abs_log_sub_add_sum_range_le (x:=x) (by rwa [abs_of_nonneg hx0]) m
  rw [abs_of_nonneg hx0] at h
  have he : 1-x=(n:ℝ)/(2:ℝ)^k := by dsimp [x]; ring
  rw [he, Real.log_div hn'.ne' (ne_of_gt hpow), Real.log_pow] at h
  have hu := (abs_le.mp h).2
  have hl := Real.log_two_lt_d9.le
  have hkl := mul_le_mul_of_nonneg_left hl (show (0:ℝ)≤k by positivity)
  have hcast : (rationalLogUpperPrecise n k m : ℝ)=
      (k:ℝ)*(6931471808/10000000000)-
        (∑ i ∈ Finset.range m, x^(i+1)/(i+1))+x^(m+1)/((n:ℝ)/(2:ℝ)^k) := by
    simp only [rationalLogUpperPrecise, Rat.cast_add, Rat.cast_sub, Rat.cast_mul,
      Rat.cast_div, Rat.cast_pow, Rat.cast_natCast, Rat.cast_one, Rat.cast_sum,
      Rat.cast_ofNat]
    rw [show (1-(1-(n:ℝ)/2^k))=(n:ℝ)/2^k by ring]
  rw [hcast]
  norm_num only at hkl
  linarith

theorem rationalLogLowerPrecise_le_log {n k m : ℕ} (hn : 0<n) (hk : n≤2^k) :
    (rationalLogLowerPrecise n k m : ℝ)≤Real.log (n:ℝ) := by
  let x : ℝ := 1-(n:ℝ)/(2:ℝ)^k
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have hpow : 0<(2:ℝ)^k := by positivity
  have hk' : (n:ℝ)≤(2:ℝ)^k := by exact_mod_cast hk
  have hx0 : 0≤x := by dsimp [x]; exact sub_nonneg.mpr ((div_le_one hpow).mpr hk')
  have hx1 : x<1 := by dsimp [x]; have := div_pos hn' hpow; linarith
  have h := Real.abs_log_sub_add_sum_range_le (x:=x) (by rwa [abs_of_nonneg hx0]) m
  rw [abs_of_nonneg hx0] at h
  have he : 1-x=(n:ℝ)/(2:ℝ)^k := by dsimp [x]; ring
  rw [he, Real.log_div hn'.ne' (ne_of_gt hpow), Real.log_pow] at h
  have hu := (abs_le.mp h).1
  have hl := Real.log_two_gt_d9.le
  have hkl := mul_le_mul_of_nonneg_left hl (show (0:ℝ)≤k by positivity)
  have hcast : (rationalLogLowerPrecise n k m : ℝ)=
      (k:ℝ)*(6931471803/10000000000)-
        (∑ i ∈ Finset.range m, x^(i+1)/(i+1))-x^(m+1)/((n:ℝ)/(2:ℝ)^k) := by
    simp only [rationalLogLowerPrecise, Rat.cast_add, Rat.cast_sub, Rat.cast_mul,
      Rat.cast_div, Rat.cast_pow, Rat.cast_natCast, Rat.cast_one, Rat.cast_sum,
      Rat.cast_ofNat]
    rw [show (1-(1-(n:ℝ)/2^k))=(n:ℝ)/2^k by ring]
  rw [hcast]
  norm_num only at hkl
  linarith

/-- Dyadic scaling through the finite prime-sum cutoff, with a total fallback. -/
def logDyadicExponentPrecise (n : ℕ) : ℕ :=
  if n≤256 then logDyadicExponent n else if n≤512 then 9 else if n≤1024 then 10
  else if n≤2048 then 11 else if n≤4096 then 12 else if n≤8192 then 13
  else if n≤16384 then 14 else if n≤32768 then 15 else n

theorem le_pow_logDyadicExponentPrecise (n : ℕ) : n≤2^logDyadicExponentPrecise n := by
  unfold logDyadicExponentPrecise
  split_ifs <;> first | exact le_pow_logDyadicExponent n | (norm_num; assumption) | exact Nat.lt_two_pow_self.le

end
end TwinJacobsthal
