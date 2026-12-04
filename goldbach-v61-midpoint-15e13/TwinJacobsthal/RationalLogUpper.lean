import TwinJacobsthal.QPrimeLogTail
import Mathlib.Data.Complex.ExponentialBounds

open scoped BigOperators
namespace TwinJacobsthal
noncomputable section

/-- A rational logarithm upper bound, with the argument scaled by a power of two. -/
def rationalLogUpper (n k : ℕ) : ℚ :=
  let x : ℚ := 1-(n:ℚ)/2^k
  k*(6931471808/10000000000 : ℚ)-
    (∑ i ∈ Finset.range 8, x^(i+1)/(i+1))+x^9/(1-x)

theorem log_le_rationalLogUpper {n k : ℕ} (hn : 0<n) (hk : n≤2^k) :
    Real.log (n:ℝ)≤(rationalLogUpper n k : ℝ) := by
  let x : ℝ := 1-(n:ℝ)/(2:ℝ)^k
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have hpow : 0<(2:ℝ)^k := by positivity
  have hk' : (n:ℝ)≤(2:ℝ)^k := by exact_mod_cast hk
  have hx0 : 0≤x := by dsimp [x]; exact sub_nonneg.mpr ((div_le_one hpow).mpr hk')
  have hx1 : x<1 := by dsimp [x]; have := div_pos hn' hpow; linarith
  have h := Real.abs_log_sub_add_sum_range_le (x:=x) (by rwa [abs_of_nonneg hx0]) 8
  rw [abs_of_nonneg hx0] at h
  have he : 1-x=(n:ℝ)/(2:ℝ)^k := by dsimp [x]; ring
  rw [he, Real.log_div hn'.ne' (ne_of_gt hpow), Real.log_pow] at h
  have hu := (abs_le.mp h).2
  have hl := Real.log_two_lt_d9.le
  have hkl := mul_le_mul_of_nonneg_left hl (show (0:ℝ)≤k by positivity)
  have hcast : (rationalLogUpper n k : ℝ)=
      (k:ℝ)*(6931471808/10000000000)-
        (∑ i ∈ Finset.range 8, x^(i+1)/(i+1))+x^9/((n:ℝ)/(2:ℝ)^k) := by
    simp only [rationalLogUpper, Rat.cast_add, Rat.cast_sub, Rat.cast_mul,
      Rat.cast_div, Rat.cast_pow, Rat.cast_natCast, Rat.cast_one, Rat.cast_sum,
      Rat.cast_ofNat]
    rw [show (1-(1-(n:ℝ)/2^k))=(n:ℝ)/2^k by ring]
  rw [hcast]
  norm_num only at hkl
  linarith

/-- A kernel-reducible choice of dyadic scaling, efficient at the certificate cutoff. -/
def logDyadicExponent (n : ℕ) : ℕ :=
  if n≤2 then 1 else if n≤4 then 2 else if n≤8 then 3 else if n≤16 then 4
  else if n≤32 then 5 else if n≤64 then 6 else if n≤128 then 7
  else if n≤256 then 8 else n

theorem le_pow_logDyadicExponent (n : ℕ) : n≤2^logDyadicExponent n := by
  unfold logDyadicExponent
  split_ifs <;> first | (norm_num; assumption) | exact Nat.lt_two_pow_self.le

theorem log_le_dyadic_rationalLogUpper {n : ℕ} (hn : 0<n) :
    Real.log (n:ℝ)≤(rationalLogUpper n (logDyadicExponent n) : ℝ) :=
  log_le_rationalLogUpper hn (le_pow_logDyadicExponent n)

/-- A rational majorant for each prime logarithmic term. -/
def qPrimeLogRationalUpper (n : ℕ) : ℚ :=
  if n.Prime ∧ 5≤n then
    6*rationalLogUpper n (logDyadicExponent n)/(((n:ℚ)-1)*((n:ℚ)^2+2)) else 0

theorem qPrimeLogTerm_le_rationalUpper (n : ℕ) :
    qPrimeLogTerm n≤(qPrimeLogRationalUpper n : ℝ) := by
  unfold qPrimeLogTerm qPrimeLogRationalUpper
  split_ifs with h
  · have hn : (5:ℝ)≤n := by exact_mod_cast h.2
    have hl := log_le_dyadic_rationalLogUpper (n:=n) (by omega)
    simp only [Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_sub,
      Rat.cast_natCast, Rat.cast_one, Rat.cast_add, Rat.cast_pow]
    unfold qPrimeLogWeight
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hl (by norm_num))
      (mul_nonneg (by linarith) (by positivity))
  · simp

theorem qPrimeLogPartial_le_rationalUpper (N : ℕ) :
    qPrimeLogPartial N≤((∑ n ∈ Finset.range N, qPrimeLogRationalUpper n : ℚ) : ℝ) := by
  rw [Rat.cast_sum]
  exact Finset.sum_le_sum (fun n _ => qPrimeLogTerm_le_rationalUpper n)

end
end TwinJacobsthal
