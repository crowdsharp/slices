import OddPerfectDag.Specs
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.Ring

open OddPerfectDag.Specs

namespace OddPerfectDag.TouchardCongruenceEliminator

private theorem powers_mod {m p : ℕ} (hp : p ≡ 1 [MOD m]) (r : ℕ) :
    (∑ i ∈ Finset.range r, p ^ i) ≡ r [MOD m] := by
  have h := Nat.ModEq.sum (s := Finset.range r) (fun i _ => hp.pow i)
  simpa using h

private theorem dvd_paired_powers {p d : ℕ} (hd : d ∣ p + 1) (k : ℕ) :
    d ∣ ∑ i ∈ Finset.range (2 * k), p ^ i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, show 2 * k + 2 = (2 * k + 1) + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, Nat.add_assoc]
    apply Nat.dvd_add ih
    have hpair : p ^ (2 * k) + p ^ (2 * k + 1) = p ^ (2 * k) * (p + 1) := by
      rw [pow_succ, Nat.mul_add, Nat.mul_one, Nat.add_comm]
    rw [hpair]
    exact dvd_mul_of_dvd_right hd _

private theorem powers_lt_twice_last (p : ℕ) (hp : 2 ≤ p) (r : ℕ) :
    (∑ i ∈ Finset.range (r + 1), p ^ i) < 2 * p ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have h := Nat.mul_le_mul_left (p ^ r) hp
    rw [Nat.mul_comm (p ^ r) 2] at h
    omega

private theorem euler_form : EulerSpecialPrimeEliminatorSpec := by
  classical
  intro N ⟨hN, hOdd, hPerfect⟩
  have hN0 : N ≠ 0 := by omega
  let primes := N.primeFactors
  let expn := N.factorization
  let part (p : ℕ) := ∑ i ∈ Finset.range (expn p + 1), p ^ i
  have hsigma : ArithmeticFunction.sigma 1 N = 2 * N := by
    simpa [ArithmeticFunction.sigma_apply] using hPerfect
  have hsig : (∏ p ∈ primes, part p) = 2 * N := by
    have hm := ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul
      (k := 1) hN0
    simpa [primes, part, expn] using hm.symm.trans hsigma
  have hprime (p : ℕ) (hp : p ∈ primes) : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  have hoddp (p : ℕ) (hp : p ∈ primes) : p % 2 = 1 := by
    have hdiv := Nat.dvd_of_mem_primeFactors hp
    by_contra! hh
    have h2 : 2 ∣ p := by omega
    have hbad := h2.trans hdiv
    omega
  have hparity (p : ℕ) (hp : p ∈ primes) : part p % 2 = (expn p + 1) % 2 :=
    powers_mod (show p ≡ 1 [MOD 2] from hoddp p hp) _
  obtain ⟨p, hp, hpEven⟩ : ∃ p ∈ primes, 2 ∣ part p := by
    by_contra! h
    have hm := Nat.ModEq.prod_one (s := primes) (f := part)
      (fun q hq => show part q ≡ 1 [MOD 2] from by
        have := h q hq
        change part q % 2 = 1
        omega)
    rw [hsig] at hm
    change (2 * N) % 2 = 1 at hm
    omega
  have hN4 : ¬ 4 ∣ 2 * N := by omega
  have hpart4 : part p % 4 = 2 := by
    have hpdiv := Finset.dvd_prod_of_mem part hp
    rw [hsig] at hpdiv
    have hnot : ¬ 4 ∣ part p := fun hd => hN4 (hd.trans hpdiv)
    omega
  have hEvenOthers (q : ℕ) (hq : q ∈ primes.erase p) : (expn q) % 2 = 0 := by
    have hpar := hparity q (Finset.mem_erase.mp hq).2
    by_contra! h
    have h2 : 2 ∣ part q := by omega
    have h2prod := h2.trans (Finset.dvd_prod_of_mem part hq)
    have h4 : 4 ∣ part p * ∏ q ∈ primes.erase p, part q := mul_dvd_mul hpEven h2prod
    rw [Finset.mul_prod_erase primes part hp, hsig] at h4
    exact hN4 h4
  have heOdd : expn p % 2 = 1 := by
    have := hparity p hp
    omega
  have hp4 : p % 4 = 1 := by
    have hodd := hoddp p hp
    by_contra! hh
    have hthree : p % 4 = 3 := by omega
    have hk : 2 * ((expn p + 1) / 2) = expn p + 1 := by omega
    have hd := dvd_paired_powers (show 4 ∣ p + 1 by omega) ((expn p + 1) / 2)
    rw [hk] at hd
    change 4 ∣ part p at hd
    omega
  have he4 : expn p % 4 = 1 := by
    have hh := powers_mod (show p ≡ 1 [MOD 4] from hp4) (expn p + 1)
    change part p % 4 = (expn p + 1) % 4 at hh
    omega
  let s := ∏ q ∈ primes.erase p, q ^ (expn q / 2)
  have hsSquare : s ^ 2 = ∏ q ∈ primes.erase p, q ^ expn q := by
    unfold s
    rw [← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro q hq
    have hEven := hEvenOthers q hq
    rw [← pow_mul, show expn q / 2 * 2 = expn q by omega]
  have hform : N = p ^ expn p * s ^ 2 := by
    rw [hsSquare, Finset.mul_prod_erase primes (fun q => q ^ expn q) hp]
    exact Nat.prod_primeFactors_pow_factorization hN0
  have hcop : Nat.Coprime p s := by
    unfold s
    apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hq
    simpa using Nat.coprime_pow_primes 1 (expn q / 2) (hprime p hp) (hprime q hmem) hne.symm
  have hs : 1 < s := by
    by_contra! h
    have hs0 : s ≠ 0 := by
      intro hzero
      simp [hzero] at hform
      exact hN0 hform
    have hs1 : s = 1 := by omega
    have hpower : N = p ^ expn p := by simpa [hs1] using hform
    rw [hpower, ArithmeticFunction.sigma_one_apply_prime_pow (hprime p hp)] at hsigma
    exact (ne_of_lt (powers_lt_twice_last p (hprime p hp).two_le (expn p))) hsigma
  exact ⟨p, expn p, s, hprime p hp, hp4, he4, hs, hcop, hform⟩

theorem touchard_congruence_ok : TouchardCongruenceEliminatorSpec := by
  intro N hN
  obtain ⟨p, e, s, hp, hp4, he4, _, hcop, hform⟩ := euler_form N hN
  have hOdd := hN.2.1
  have hsOdd : s % 2 = 1 := by
    by_contra! hs
    have hds : 2 ∣ s := by omega
    have hd : 2 ∣ s ^ 2 := hds.trans (dvd_pow_self _ (by decide))
    have hn := dvd_mul_of_dvd_right hd (p ^ e)
    rw [← hform] at hn
    omega
  have hs4 : s ^ 2 % 4 = 1 := by
    have h : s % 4 = 1 ∨ s % 4 = 3 := by omega
    rw [Nat.pow_mod]
    rcases h with h | h <;> simp [h]
  have hp4pow : p ^ e % 4 = 1 := by rw [Nat.pow_mod, hp4, one_pow]; rfl
  have hN4 : N % 4 = 1 := by rw [hform, Nat.mul_mod, hp4pow, hs4]
  have hp3n : ¬ 3 ∣ p := by
    intro hd
    rcases (Nat.dvd_prime hp).mp hd with he | he <;> omega
  by_cases hd : 3 ∣ N
  · have hDs : 3 ∣ s := by
      rw [hform, Nat.prime_three.dvd_mul] at hd
      exact Nat.prime_three.dvd_of_dvd_pow
        (hd.resolve_left (fun h => hp3n (Nat.prime_three.dvd_of_dvd_pow h)))
    obtain ⟨a, ha⟩ := hDs
    have h9 : 9 ∣ N := by
      refine ⟨p ^ e * a ^ 2, ?_⟩
      rw [hform, ha]
      ring
    exact Or.inr (by omega)
  · have hs3 : s % 3 = 1 ∨ s % 3 = 2 := by
      have hnd : ¬ 3 ∣ s := by
        intro h
        apply hd
        rw [hform]
        exact dvd_mul_of_dvd_right (h.trans (dvd_pow_self _ (by decide))) _
      omega
    have hp3 : p % 3 = 1 := by
      by_contra! hn
      have hpTwo : p % 3 = 2 := by omega
      have h3 := dvd_paired_powers (show 3 ∣ p + 1 by omega) ((e + 1) / 2)
      rw [show 2 * ((e + 1) / 2) = e + 1 by omega] at h3
      have hσ : ArithmeticFunction.sigma 1 N = 2 * N := by
        simpa [ArithmeticFunction.sigma_apply] using hN.2.2
      have hCopPow : Nat.Coprime (p ^ e) (s ^ 2) := (hcop.pow_left _).pow_right _
      rw [hform, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hCopPow,
        ArithmeticFunction.sigma_one_apply_prime_pow hp, ← hform] at hσ
      have hbad := dvd_mul_of_dvd_left h3 (ArithmeticFunction.sigma 1 (s ^ 2))
      rw [hσ] at hbad
      omega
    have hp3pow : p ^ e % 3 = 1 := by rw [Nat.pow_mod, hp3, one_pow]; rfl
    have hs3sq : s ^ 2 % 3 = 1 := by
      rw [Nat.pow_mod]
      rcases hs3 with h | h <;> simp [h]
    have hN3 : N % 3 = 1 := by rw [hform, Nat.mul_mod, hp3pow, hs3sq]
    exact Or.inl (by omega)

#print axioms touchard_congruence_ok

end OddPerfectDag.TouchardCongruenceEliminator
