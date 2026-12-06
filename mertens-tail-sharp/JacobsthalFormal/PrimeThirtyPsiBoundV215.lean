import JacobsthalFormal.PrimeThirtyAsymptoticV215
set_option autoImplicit false
namespace JacobsthalFormal
open scoped BigOperators
noncomputable section

theorem primePsiNat_le_n_log (n : ℕ) : primePsiNat n≤(n:ℝ)*Real.log n := by
  have he : primePsiNat n=∑ i ∈ Finset.range n, ArithmeticFunction.vonMangoldt (i+1) := by
    unfold primePsiNat
    rw [Finset.sum_range_succ']
    simp
  rw [he]
  calc
    _≤∑ _i ∈ Finset.range n, Real.log (n:ℝ) := by
      apply Finset.sum_le_sum
      intro i hi
      apply ArithmeticFunction.vonMangoldt_le_log.trans
      apply Real.log_le_log (by positivity : (0:ℝ)<(i+1:ℕ))
      exact_mod_cast (show i+1≤n by have := Finset.mem_range.mp hi; omega)
    _=_ := by simp

theorem primeThirty_scale_ge_one : (1:ℝ)≤(6/5)*primeThirtyConstant := by
  have h := primeThirtyConstant_bounds.1
  linarith

theorem primeThirty_log6_lower : (3/2:ℝ)≤Real.log 6 := by
  rw [show (6:ℝ)=2*3 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
  have h2 := primePowerUpperLog2_bounds.1
  have h3 := primePowerUpperLog3_bounds.1
  linarith

theorem primePsiNat_thirty_upper_small {n : ℕ} (hn : n<30) :
    primePsiNat n≤(6/5)*primeThirtyConstant*n+2*(Real.log (n:ℝ)+1)^2+35 := by
  by_cases hn0 : n=0
  · subst n
    norm_num [primePsiNat]
  have hn1 : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
  have hL0 := Real.log_nonneg hn1
  have hL : Real.log (n:ℝ)≤7/2 := by
    have h := Real.log_le_log (by linarith : (0:ℝ)<n) (show (n:ℝ)≤30 by exact_mod_cast (show n≤30 by omega))
    rw [primeThirty_log30] at h
    have h2 := primePowerUpperLog2_bounds.2
    have h3 := primePowerUpperLog3_bounds.2
    have h5 := primePowerUpperLog5_bounds.2
    linarith
  have hlin := mul_le_mul_of_nonneg_right primeThirty_scale_ge_one (show (0:ℝ)≤n by positivity)
  have hpsi := primePsiNat_le_n_log n
  have hn30 : (n:ℝ)≤30 := by exact_mod_cast (show n≤30 by omega)
  by_cases hL1 : Real.log (n:ℝ)≤1
  · have hm := mul_le_mul_of_nonneg_left hL1 (show (0:ℝ)≤n by positivity)
    nlinarith [sq_nonneg (Real.log (n:ℝ)+1)]
  · have hm := mul_le_mul_of_nonneg_right hn30 (show 0≤Real.log (n:ℝ)-1 by linarith)
    nlinarith [sq_nonneg (Real.log (n:ℝ)-7/2)]

/-- The sixth-scale recurrence gives an explicit global bound, with logarithmic-square error. -/
theorem primePsiNat_thirty_upper (n : ℕ) :
    primePsiNat n≤(6/5)*primeThirtyConstant*n+2*(Real.log (n:ℝ)+1)^2+35 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n<30
    · exact primePsiNat_thirty_upper_small hn
    have hn30 : 30≤n := by omega
    have hq : 1≤n/6 := (Nat.le_div_iff_mul_le (by decide : 0<6)).mpr (by omega)
    have hq0 : (0:ℝ)<(n/6:ℕ) := by exact_mod_cast (show 0<n/6 by omega)
    have hn0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    have hi := ih (n/6) (Nat.div_lt_self (by omega) (by decide))
    have hqle : ((n/6:ℕ):ℝ)≤(n:ℝ)/6 := Nat.cast_div_le
    have hlogs := Real.log_le_log hq0 hqle
    rw [Real.log_div hn0.ne' (by norm_num : (6:ℝ)≠0)] at hlogs
    have hqlog : 0≤Real.log ((n/6:ℕ):ℝ)+1 := by
      have := Real.log_nonneg (show (1:ℝ)≤(n/6:ℕ) by exact_mod_cast hq)
      linarith
    have hlog : Real.log ((n/6:ℕ):ℝ)+1≤Real.log (n:ℝ)-1/2 := by
      have := primeThirty_log6_lower
      linarith
    have hsq := pow_le_pow_left₀ hqlog hlog 2
    have hlin := mul_le_mul_of_nonneg_left hqle (show 0≤(6/5)*primeThirtyConstant by have := primeThirty_scale_ge_one; linarith)
    have hrec := primePsiNat_sixth_recurrence n
    have hA := (primeThirtyFactorial_bounds hn30).2
    have hL0 := Real.log_nonneg (show (1:ℝ)≤n by exact_mod_cast (show 1≤n by omega))
    nlinarith

theorem primeThetaNat_thirty_upper (n : ℕ) :
    primeThetaNat n≤(6/5)*primeThirtyConstant*n+2*(Real.log (n:ℝ)+1)^2+35 :=
  (primeThetaNat_le_primePsiNat n).trans (primePsiNat_thirty_upper n)

end
end JacobsthalFormal
