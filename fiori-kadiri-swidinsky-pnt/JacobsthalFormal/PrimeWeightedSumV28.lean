import JacobsthalFormal.PrimeChebyshevV28
set_option autoImplicit false
namespace JacobsthalFormal
open scoped BigOperators
noncomputable section

/-- The first term of Legendre's factorial valuation formula. -/
theorem prime_div_le_factorization_factorial {p : ℕ} (hp : p.Prime) (n : ℕ) :
    n/p ≤ (Nat.factorial n).factorization p := by
  apply (hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero n)).mp
  apply (hp.pow_dvd_factorial_iff (b := Nat.log p n+2) (by omega)).mpr
  have h := Finset.single_le_sum (fun i (_ : i ∈ Finset.Ico 1 (Nat.log p n+2)) =>
    Nat.zero_le (n/p^i)) (show 1 ∈ Finset.Ico 1 (Nat.log p n+2) by simp)
  simpa using h

/-- Prime logarithms weighted by the first factorial multiplicity fit below
log(n!), with no unproved estimate of the von Mangoldt function. -/
theorem prime_floor_log_sum_le_factorial (n : ℕ) :
    (∑ p∈(Finset.range (n+1)).filter Nat.Prime,((n/p:ℕ):ℝ)*Real.log (p:ℝ)) ≤
      Real.log (Nat.factorial n:ℝ) := by
  have he : (Nat.factorial n).factorization.support =
      (Finset.range (n+1)).filter Nat.Prime := by
    ext p
    simp only [Nat.support_factorization,Nat.mem_primeFactors,Finset.mem_filter,
      Finset.mem_range]
    constructor
    · rintro ⟨hp,hpd,_⟩
      exact ⟨by have := hp.dvd_factorial.mp hpd; omega,hp⟩
    · rintro ⟨hpn,hp⟩
      exact ⟨hp,hp.dvd_factorial.mpr (by omega),Nat.factorial_ne_zero n⟩
  rw [Real.log_nat_eq_sum_factorization,Finsupp.sum,he]
  apply Finset.sum_le_sum
  intro p hp
  have hprime := (Finset.mem_filter.mp hp).2
  apply mul_le_mul_of_nonneg_right
  · exact_mod_cast prime_div_le_factorization_factorial hprime n
  · exact Real.log_nonneg (by exact_mod_cast hprime.one_lt.le)

/-- An elementary global weighted-prime estimate. Its constant is explicit,
and the assertion is valid at every positive natural endpoint. -/
theorem prime_weighted_sum_le_log_add (n : ℕ) (hn : 0 < n) :
    (∑ p∈(Finset.range (n+1)).filter Nat.Prime,Real.log (p:ℝ)/(p:ℝ)) ≤
      Real.log (n:ℝ)+Real.log 4 := by
  have hpoint : ∀ p∈(Finset.range (n+1)).filter Nat.Prime,
      (n:ℝ)*(Real.log (p:ℝ)/(p:ℝ)) ≤ ((n/p:ℕ):ℝ)*Real.log (p:ℝ)+Real.log (p:ℝ) := by
    intro p hp
    have hprime := (Finset.mem_filter.mp hp).2
    have hp0 : (0:ℝ) < p := by exact_mod_cast hprime.pos
    have hdiv : (n:ℝ)/(p:ℝ) ≤ ((n/p:ℕ):ℝ)+1 := by
      apply (div_le_iff₀ hp0).mpr
      have h := Nat.div_add_mod n p
      have hr := Nat.mod_lt n hprime.pos
      have hh : n ≤ (n/p+1)*p := by nlinarith
      exact_mod_cast hh
    have hm := mul_le_mul_of_nonneg_right hdiv
      (Real.log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast hprime.one_lt.le))
    convert hm using 1 <;> ring
  have hsum := Finset.sum_le_sum hpoint
  rw [← Finset.mul_sum,Finset.sum_add_distrib] at hsum
  have hf := prime_floor_log_sum_le_factorial n
  have ht := primeThetaNat_le n
  change (∑ p∈(Finset.range (n+1)).filter Nat.Prime,Real.log (p:ℝ)) ≤ (n:ℝ)*Real.log 4 at ht
  have hfact : Real.log (Nat.factorial n:ℝ) ≤ (n:ℝ)*Real.log (n:ℝ) := by
    have hp : (0:ℝ) < Nat.factorial n := by exact_mod_cast Nat.factorial_pos n
    have hpow : (Nat.factorial n:ℝ) ≤ (n:ℝ)^n := by exact_mod_cast Nat.factorial_le_pow n
    exact (Real.log_le_log hp hpow).trans_eq (Real.log_pow (n:ℝ) n)
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  apply (mul_le_mul_iff_right₀ hn0).mp
  nlinarith
end
end JacobsthalFormal
