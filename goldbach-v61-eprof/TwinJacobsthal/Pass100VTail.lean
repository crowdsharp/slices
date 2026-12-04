import TwinJacobsthal.Pass99VBoth
open scoped BigOperators
open Filter Topology
namespace TwinJacobsthal.Pass100
noncomputable section

def primeLogBefore (n : ℕ) : ℝ := ∑ p ∈ n.primesBelow, Real.log p

private theorem theta_cap (n : ℕ) : primeLogBefore (n+1) ≤ (139/100)*n := by
  have h := prime_log_sum_le_log_four n
  have h4 : Real.log 4 ≤ (139/100:ℝ) := by
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]
    linarith [Real.log_two_lt_d9]
  exact h.trans (by simpa only [mul_comm] using mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg n))

private theorem theta_jump (n : ℕ) : primeLogBefore (n+1) =
    primeLogBefore n + if n.Prime then Real.log n else 0 := by
  unfold primeLogBefore
  rw [Nat.primesBelow_succ]
  split_ifs <;> simp [Finset.sum_insert,Nat.not_mem_primesBelow,add_comm]

private def remainder (n : ℕ) := (29/10:ℝ)/((n:ℝ)-1) - primeLogBefore n/((n:ℝ)-1)^2

private theorem remainder_nonneg {n : ℕ} (hn : 32 ≤ n) : 0 ≤ remainder n := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
  have hm : (0:ℝ)<m := by exact_mod_cast (show 0<m by omega)
  have hh := theta_cap m
  unfold remainder
  push_cast
  rw [show (m:ℝ)+1-1=m by ring]
  apply sub_nonneg.mpr
  rw [div_le_div_iff₀ (sq_pos_of_pos hm) hm]
  nlinarith [mul_le_mul_of_nonneg_right hh hm.le, sq_nonneg (m:ℝ)]

private theorem budget_step {n : ℕ} (hn : 32 ≤ n) :
    (if n.Prime then Real.log (n:ℝ) else 0)/((n:ℝ)-1)^2 ≤
      remainder n-remainder (n+1) := by
  let x : ℝ := n
  have hx : 32 ≤ x := by dsimp only [x]; exact_mod_cast hn
  have hx0 : 0<x := by linarith
  have hx1 : 0<x-1 := by linarith
  have ht := theta_cap n
  have delta : 0 ≤ 1/(x-1)^2 - 1/x^2 := sub_nonneg.mpr
    (one_div_le_one_div_of_le (sq_pos_of_pos hx1) (pow_le_pow_left₀ hx1.le (by linarith) 2))
  have h := mul_le_mul_of_nonneg_right ht delta
  have ha : (139/100:ℝ)*x*(1/(x-1)^2-1/x^2) ≤ 29/10*(1/(x-1)-1/x) := by
    have hfirst : (139/100:ℝ)*(2*x-1) ≤ (29/10)*(x-1) := by linarith
    have he : x*(1/(x-1)^2-1/x^2)=(2*x-1)/((x-1)^2*x) := by field_simp; ring
    have he' : 1/(x-1)-1/x=(x-1)/((x-1)^2*x) := by field_simp; ring
    rw [mul_assoc,he,he',← mul_div_assoc,← mul_div_assoc]
    exact div_le_div_of_nonneg_right hfirst (mul_pos (sq_pos_of_pos hx1) hx0).le
  have hb := h.trans ha
  have hj := theta_jump n
  unfold remainder
  push_cast
  change _/(x-1)^2 ≤ 29/10/(x-1)-primeLogBefore n/(x-1)^2-
    (29/10/(x+1-1)-primeLogBefore (n+1)/(x+1-1)^2)
  rw [add_sub_cancel_right]
  rw [← sub_eq_iff_eq_add'] at hj
  rw [← hj]
  simp only [div_eq_mul_inv] at hb ⊢
  linarith only [hb]

private theorem finite_loss (N k : ℕ) (hN : 32 ≤ N) :
    (twinPrimePartialProduct N-twinPrimePartialProduct (N+k))*Real.log N ≤
     twinPrimePartialProduct N*(remainder N-remainder (N+k)) := by
  have hn : (32:ℝ) ≤ N := by exact_mod_cast hN
  have hP := (twinPrimePartialProduct_pos N).le
  have hl : 0 ≤ Real.log (N:ℝ) := Real.log_nonneg (by linarith)
  induction k with
  | zero => simp
  | succ k ih =>
    let n := N+k
    have hle : N ≤ n := Nat.le_add_right _ _
    have hR : (N:ℝ) ≤ n := by exact_mod_cast hle
    have hstep : twinPrimePartialProduct (n+1) = twinPrimePartialProduct n*twinPrimeFactorNat n := by
      simp only [twinPrimePartialProduct, Finset.prod_range_succ]
    have hb := mul_le_mul_of_nonneg_left (budget_step (hN.trans hle)) hP
    change (twinPrimePartialProduct N-twinPrimePartialProduct n)*_ ≤ _*(remainder N-remainder n) at ih
    change (twinPrimePartialProduct N-twinPrimePartialProduct (n+1))*_ ≤ _*(remainder N-remainder (n+1))
    rw [hstep]
    by_cases hp : n.Prime
    · rw [if_pos hp] at hb
      simp only [twinPrimeFactorNat,if_pos (show n.Prime ∧ 3≤n from ⟨hp,by omega⟩),twinLocalFactor]
      have hh := mul_le_mul (twinPrimePartialProduct_antitone hle)
        (Real.log_le_log (by linarith : 0<(N:ℝ)) hR) hl hP
      have hc := div_le_div_of_nonneg_right hh (sq_nonneg ((n:ℝ)-1))
      simp only [div_eq_mul_inv] at hb hc ⊢
      linarith only [ih,hb,hc]
    · simp only [if_neg hp,zero_div,mul_zero] at hb
      simp only [twinPrimeFactorNat,hp,false_and,if_false,mul_one]
      linarith only [ih,hb]

theorem tail_of_prime_log {N : ℕ} (hN : 32 ≤ N) :
    twinPrimePartialProduct N-twinPrimeConstant ≤ twinPrimePartialProduct N *
      ((29/10)/((N:ℝ)-1)-primeLogBefore N/((N:ℝ)-1)^2)/Real.log N := by
  have hn : (32:ℝ) ≤ N := by exact_mod_cast hN
  have hl : 0 < Real.log (N:ℝ) := Real.log_pos (by linarith)
  change _ ≤ twinPrimePartialProduct N * remainder N / Real.log N
  have h : twinPrimePartialProduct N-twinPrimePartialProduct N * remainder N / Real.log N ≤ twinPrimeConstant := by
    apply ge_of_tendsto twinPrimePartialProduct_tendsto
    filter_upwards [eventually_ge_atTop N] with M hM
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hM
    have hf := finite_loss N k hN
    have hr := mul_nonneg (twinPrimePartialProduct_pos N).le (remainder_nonneg (hN.trans hM))
    have ht : twinPrimePartialProduct N-twinPrimePartialProduct (N+k) ≤
        twinPrimePartialProduct N * remainder N / Real.log N := (le_div_iff₀ hl).mpr (by linarith only [hf,hr])
    linarith only [ht]
  linarith only [h]

theorem tail_three {N : ℕ} (hN : 32≤N) :
    twinPrimePartialProduct N-twinPrimeConstant ≤ twinPrimePartialProduct N*3/((N:ℝ)*Real.log N) := by
  have h := tail_of_prime_log hN
  have hp := (twinPrimePartialProduct_pos N).le
  have hn : (32:ℝ) ≤ N := by exact_mod_cast hN
  have hl := Real.log_pos (show 1 < (N:ℝ) by linarith)
  have hθ : 0 ≤ primeLogBefore N := Finset.sum_nonneg (fun p hp => Real.log_nonneg
    (by exact_mod_cast (Nat.prime_of_mem_primesBelow hp).one_lt.le))
  have hrat : (29/10:ℝ)/((N:ℝ)-1) ≤ 3/N := (div_le_div_iff₀ (by linarith) (by linarith)).mpr (by linarith)
  have h0 := div_nonneg hθ (sq_nonneg ((N:ℝ)-1))
  have hb := mul_le_mul_of_nonneg_left (show (29/10:ℝ)/((N:ℝ)-1)-primeLogBefore N/((N:ℝ)-1)^2 ≤ 3/N by linarith) hp
  exact h.trans ((div_le_div_of_nonneg_right hb hl.le).trans_eq (by ring))

end
end TwinJacobsthal.Pass100
