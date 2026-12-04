import TwinJacobsthal.PrimeLogChebyshev
import TwinJacobsthal.GLogCoefficientNumerics

open scoped BigOperators
namespace TwinJacobsthal
noncomputable section

/-- The denominator correction is the already controlled prime logarithmic sum,
with the two omitted small primes restored exactly. -/
theorem prime_log_denominator_correction {p : ℕ} (hp : p.Prime) :
    Real.log (p:ℝ)/((p:ℝ)-1)-Real.log (p:ℝ)/p =
      (if p=2 then Real.log 2/2 else 0)+(if p=3 then Real.log 3/6 else 0)+gPrimeLogTerm p/2 := by
  by_cases h2 : p=2
  · subst p
    norm_num [gPrimeLogTerm]
    ring
  by_cases h3 : p=3
  · subst p
    norm_num [gPrimeLogTerm]
    ring
  have h5 : 5 ≤ p := by
    have h4 : p ≠ 4 := by intro h; subst p; norm_num at hp
    have ht := hp.two_le
    omega
  have hp0 : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hpr : (1:ℝ)<p := by exact_mod_cast hp.one_lt
  have hp1 : (p:ℝ)-1 ≠ 0 := by linarith
  simp only [if_neg h2, if_neg h3, zero_add, gPrimeLogTerm, if_pos (show p.Prime ∧ 5≤p from ⟨hp,h5⟩), gPrimeLogWeight]
  field_simp [hp0, hp1]
  ring

/-- This correction is bounded for every finite prime set, independently of its cutoff. -/
theorem prime_log_denominator_correction_sum_le_one (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime) :
    (∑ p ∈ s, Real.log (p:ℝ)/((p:ℝ)-1))-(∑ p ∈ s, Real.log (p:ℝ)/p) ≤ 1 := by
  have he : (∑ p ∈ s, Real.log (p:ℝ)/((p:ℝ)-1))-(∑ p ∈ s, Real.log (p:ℝ)/p) =
      (∑ p ∈ s, if p=2 then Real.log 2/2 else 0)+
      (∑ p ∈ s, if p=3 then Real.log 3/6 else 0)+(∑ p ∈ s,gPrimeLogTerm p)/2 := by
    rw [← Finset.sum_sub_distrib]
    calc
      _ = ∑ p ∈ s, ((if p=2 then Real.log 2/2 else 0)+
          (if p=3 then Real.log 3/6 else 0)+gPrimeLogTerm p/2) :=
        Finset.sum_congr rfl (fun p hp => prime_log_denominator_correction (hs p hp))
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_div]
  have h2 : (∑ p ∈ s, if p=2 then Real.log 2/2 else 0) ≤ Real.log 2/2 := by
    simp only [Finset.sum_ite_eq']
    split_ifs <;> first | exact le_rfl | positivity
  have h3 : (∑ p ∈ s, if p=3 then Real.log 3/6 else 0) ≤ Real.log 3/6 := by
    simp only [Finset.sum_ite_eq']
    split_ifs <;> first | exact le_rfl | positivity
  have hg : (∑ p ∈ s,gPrimeLogTerm p) ≤ gPrimeLogSum :=
    gPrimeLogTerm_summable.sum_le_tsum s (fun p _ => gPrimeLogTerm_nonneg p)
  rw [he]
  linarith [gPrimeLogSum_enclosure.2, Real.log_two_lt_d9, log_three_enclosure_pass34.2]

theorem prime_log_div_sum_lower {N : ℕ} (hN : 1 ≤ N) :
    Real.log N-2 ≤ ∑ p ∈ (N+1).primesBelow, Real.log (p:ℝ)/p := by
  have hc := prime_log_denominator_correction_sum_le_one (N+1).primesBelow
    (fun p hp => (Nat.mem_primesBelow.mp hp).2)
  linarith [prime_log_pred_sum_lower hN]

/-- An explicit first Mertens estimate, proved without a prime number theorem. -/
theorem prime_log_div_sum_abs_error {N : ℕ} (hN : 1 ≤ N) :
    |(∑ p ∈ (N+1).primesBelow, Real.log (p:ℝ)/p)-Real.log N| ≤ 2 := by
  have h4 : Real.log 4 ≤ (2:ℝ) := by
    rw [show (4:ℝ)=2^2 by norm_num, Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  rw [abs_le]
  constructor <;> linarith [prime_log_div_sum_lower hN,prime_log_div_sum_le_log_add hN]

theorem prime_log_pred_sum_le_log_add {N : ℕ} (hN : 1 ≤ N) :
    (∑ p ∈ (N+1).primesBelow, Real.log (p:ℝ)/((p:ℝ)-1)) ≤ Real.log N+Real.log 4+1 := by
  have hc := prime_log_denominator_correction_sum_le_one (N+1).primesBelow
    (fun p hp => (Nat.mem_primesBelow.mp hp).2)
  linarith [prime_log_div_sum_le_log_add hN]

theorem prime_log_pred_sum_le_log_add_numeric {N : ℕ} (hN : 1 ≤ N) :
    (∑ p ∈ (N+1).primesBelow, Real.log (p:ℝ)/((p:ℝ)-1)) ≤ Real.log N+(12/5:ℝ) := by
  have h4 : Real.log 4 ≤ (7/5:ℝ) := by
    rw [show (4:ℝ)=2^2 by norm_num, Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  linarith [prime_log_pred_sum_le_log_add hN]

end
end TwinJacobsthal
