import TwinJacobsthal.PrimeLogFactorialBound
import Mathlib.NumberTheory.Primorial

open scoped BigOperators
namespace TwinJacobsthal
noncomputable section

theorem prime_log_sum_le_log_four (N : ℕ) :
    (∑ p ∈ (N+1).primesBelow, Real.log (p:ℝ)) ≤ (N:ℝ)*Real.log 4 := by
  have he : Real.log (primorial N:ℝ) = ∑ p ∈ (N+1).primesBelow, Real.log (p:ℝ) := by
    have hp : (primorial N:ℝ) = ∏ p ∈ (N+1).primesBelow, (p:ℝ) := by
      simp [primorial, Nat.primesBelow]
    rw [hp, Real.log_prod]
    intro p hp
    exact_mod_cast (Nat.mem_primesBelow.mp hp).2.ne_zero
  have hb := Real.log_le_log (by exact_mod_cast primorial_pos N)
    (show (primorial N:ℝ) ≤ (4^N:ℕ) by exact_mod_cast primorial_le_4_pow N)
  rw [he] at hb
  simpa only [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] using hb

theorem log_factorial_eq_prime_factorization (N : ℕ) :
    Real.log (N.factorial:ℝ) =
      ∑ p ∈ (N+1).primesBelow, ((N.factorial).factorization p:ℝ)*Real.log p := by
  rw [Real.log_nat_eq_sum_factorization]
  apply Finsupp.sum_of_support_subset
  · intro p hp
    have hd := Nat.mem_primeFactors.mp (show p ∈ (N.factorial).primeFactors from hp)
    exact Nat.mem_primesBelow.mpr ⟨by have := hd.1.dvd_factorial.mp hd.2.1; omega,hd.1⟩
  · intro p
    simp

theorem real_div_le_factorial_valuation_add_one (N : ℕ) {p : ℕ} (hp : p.Prime) :
    (N:ℝ)/p ≤ ((N.factorial).factorization p:ℝ)+1 := by
  have hm := Nat.mod_lt N hp.pos
  have he := Nat.div_add_mod N p
  have hn : N ≤ (N/p+1)*p := by nlinarith
  have hc : (N:ℝ) ≤ ((N/p:ℕ)+1)*(p:ℝ) := by exact_mod_cast hn
  have hf : (N/p:ℕ) ≤ (N.factorial).factorization p := div_le_factorization_factorial N hp
  have hfr : ((N/p:ℕ):ℝ) ≤ (N.factorial).factorization p := by exact_mod_cast hf
  apply (div_le_iff₀ (by exact_mod_cast hp.pos : (0:ℝ)<p)).mpr
  nlinarith

/-- The leading logarithmic coefficient is one; the error is an absolute constant. -/
theorem prime_log_div_sum_le_log_add {N : ℕ} (hN : 1 ≤ N) :
    (∑ p ∈ (N+1).primesBelow, Real.log (p:ℝ)/p) ≤ Real.log N+Real.log 4 := by
  have h : (N:ℝ)*(∑ p ∈ (N+1).primesBelow, Real.log (p:ℝ)/p) ≤
      Real.log (N.factorial:ℝ)+(∑ p ∈ (N+1).primesBelow, Real.log (p:ℝ)) := by
    rw [log_factorial_eq_prime_factorization, ← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hprime := (Nat.mem_primesBelow.mp hp).2
    have hl := Real.log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast hprime.one_lt.le)
    have hm := mul_le_mul_of_nonneg_right (real_div_le_factorial_valuation_add_one N hprime) hl
    convert hm using 1 <;> ring
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0<N by omega)
  have hu := log_factorial_le N
  have ht := prime_log_sum_le_log_four N
  nlinarith

/-- An elementary factorial lower estimate from log(1+1/N)<=1/N. -/
theorem log_factorial_lower {N : ℕ} (hN : 1 ≤ N) :
    (N:ℝ)*Real.log N-N+1 ≤ Real.log (N.factorial:ℝ) := by
  induction N,hN using Nat.le_induction with
  | base => norm_num
  | succ N hN ih =>
    have hn : (0:ℝ) < N := by exact_mod_cast (show 0<N by omega)
    have hn1 : (0:ℝ) < (N:ℝ)+1 := by linarith
    have hd := Real.log_le_sub_one_of_pos (div_pos hn1 hn)
    rw [Real.log_div hn1.ne' hn.ne'] at hd
    have he : ((N:ℝ)+1)/N-1=1/N := by field_simp
    rw [he] at hd
    have hm := (le_div_iff₀ hn).mp hd
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      Real.log_mul hn1.ne' (by exact_mod_cast Nat.factorial_ne_zero N)]
    nlinarith

theorem factorial_valuation_le_real_div (N : ℕ) {p : ℕ} (hp : p.Prime) :
    ((N.factorial).factorization p:ℝ) ≤ (N:ℝ)/((p:ℝ)-1) := by
  letI : Fact p.Prime := ⟨hp⟩
  have hn : (p-1)*(N.factorial).factorization p ≤ N := by
    rw [Nat.factorization_def _ hp, sub_one_mul_padicValNat_factorial]
    exact Nat.sub_le _ _
  have hc : (((p-1)*(N.factorial).factorization p:ℕ):ℝ) ≤ (N:ℝ) := by exact_mod_cast hn
  rw [Nat.cast_mul, Nat.cast_sub hp.one_lt.le, Nat.cast_one] at hc
  have hp1 : (1:ℝ)<p := by exact_mod_cast hp.one_lt
  apply (le_div_iff₀ (sub_pos.mpr hp1)).mpr
  nlinarith

theorem log_factorial_le_prime_log_pred_sum (N : ℕ) :
    Real.log (N.factorial:ℝ) ≤
      (N:ℝ)*(∑ p ∈ (N+1).primesBelow, Real.log (p:ℝ)/((p:ℝ)-1)) := by
  rw [log_factorial_eq_prime_factorization, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  have hprime := (Nat.mem_primesBelow.mp hp).2
  have hl := Real.log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast hprime.one_lt.le)
  convert mul_le_mul_of_nonneg_right (factorial_valuation_le_real_div N hprime) hl using 1
  ring

theorem prime_log_pred_sum_lower {N : ℕ} (hN : 1 ≤ N) :
    Real.log N-1 ≤ ∑ p ∈ (N+1).primesBelow, Real.log (p:ℝ)/((p:ℝ)-1) := by
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0<N by omega)
  have hl := log_factorial_lower hN
  have hu := log_factorial_le_prime_log_pred_sum N
  nlinarith

end
end TwinJacobsthal
