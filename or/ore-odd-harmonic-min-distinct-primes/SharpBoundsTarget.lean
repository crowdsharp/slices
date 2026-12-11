/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.OreOddHarmonicMinDistinctPrimesBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : OreOddHarmonicMinDistinctPrimesBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/or/ore-odd-harmonic-min-distinct-primes/ (exclude .lake/) -/

import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Open-Problem Frontier Constant — Ore Putative Odd Harmonic Divisor Number Minimum Distinct Prime Factors (ω(n) ≥ C) (`ore-odd-harmonic-min-distinct-primes`):
    Certified lower bound C on the number of distinct prime divisors of any odd Ore harmonic number n > 1. -/
def OreOddHarmonicMinDistinctPrimesBound (C : ℝ) : Prop :=
  ∀ n : ℕ, 1 < n → n % 2 = 1 →
    (∑ d ∈ Nat.divisors n, d) ∣ (n * (Nat.divisors n).card) →
    C ≤ ((Nat.primeFactors n).card : ℝ)

private theorem primePow_not_harmonic (p k : ℕ) (hp : p.Prime) (hk : 0 < k) :
    ¬ (∑ d ∈ (p^k).divisors, d) ∣ (p^k * (p^k).divisors.card) := by
  let S (a : ℕ) := ∑ i ∈ Finset.range (a+1), p^i
  have hmod (a : ℕ) : S a % p = 1 := by
    induction a with
    | zero => simpa [S] using Nat.mod_eq_of_lt hp.one_lt
    | succ a ih =>
      have hh : p^(a+1)%p = 0 := Nat.dvd_iff_mod_eq_zero.1 (dvd_pow_self p (by omega))
      change (∑ i ∈ Finset.range (a+1+1), p^i)%p = 1
      rw [Finset.sum_range_succ, Nat.add_mod]
      change (S a % p + p^(a+1)%p)%p = 1
      rw [ih, hh, Nat.add_zero, Nat.mod_eq_of_lt hp.one_lt]
  have hcop : Nat.Coprime p (S k) := (Nat.Prime.coprime_iff_not_dvd hp).2 (fun ht => by
    have hh := Nat.dvd_iff_mod_eq_zero.1 ht
    rw [hmod] at hh
    omega)
  have hgt : k+1 < S k := by
    calc
      k+1 = ∑ _i ∈ Finset.range (k+1), (1:ℕ) := by simp
      _ < S k := by
        apply Finset.sum_lt_sum (fun i _ => Nat.one_le_pow i p hp.pos)
        exact ⟨k, Finset.mem_range.2 (by omega), one_lt_pow₀ hp.one_lt hk.ne'⟩
  have hd : ∑ d ∈ (p^k).divisors, d = S k := by
    rw [← ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_one_apply_prime_pow hp]
  have hc : (p^k).divisors.card = k+1 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow hp]
  intro h
  rw [hd,hc] at h
  have hh : S k ∣ k+1 := (hcop.pow_left k).symm.dvd_of_dvd_mul_left h
  exact hgt.not_ge (Nat.le_of_dvd (by omega) hh)

theorem target_bound : OreOddHarmonicMinDistinctPrimesBound 2 := by
  intro n hn _ h
  have hn2 : 2 ≤ n := by omega
  have hnot : ¬ IsPrimePow n := by
    intro hh
    obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff n).1 hh
    exact primePow_not_harmonic p k hp hk h
  have hc := Finset.one_lt_card_iff_nontrivial.2 ((Nat.not_isPrimePow_iff_nontrivial_of_two_le hn2).mp hnot)
  exact_mod_cast (show 2 ≤ n.primeFactors.card by omega)

#print axioms target_bound

end SharpBounds
