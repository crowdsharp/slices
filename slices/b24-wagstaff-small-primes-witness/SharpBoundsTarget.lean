/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (Active Frontier, preferred) or v4.19.0 (Archive)
   Required Export:  SharpBounds.target_bound (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit PR to:     https://github.com/crowdsharp/slices under slices/b24-wagstaff-small-primes-witness/ (exclude .lake/) -/

import Mathlib.Tactic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.NumberTheory.LucasPrimality
namespace SharpBounds

/-- Airtight Mathlib-bound spec: at least `K` distinct odd primes `p` such that the Wagstaff number
    `(2^p + 1) / 3` is prime (`K = 10` for `p ∈ {3,5,7,11,13,17,19,23,31,43}`). -/
def B24WagstaffSmallPrimesWitnessBound (K : ℝ) : Prop :=
  ∃ S : Finset ℕ, K ≤ (S.card : ℝ) ∧
    ∀ p ∈ S, p.Prime ∧ Odd p ∧ ((2 ^ p + 1) / 3).Prime

end SharpBounds

private theorem certPrime_3 : Nat.Prime 3 := by norm_num

private theorem certPrime_11 : Nat.Prime 11 := by norm_num

private theorem certPrime_43 : Nat.Prime 43 := by norm_num

private theorem certPrime_683 : Nat.Prime 683 := by norm_num

private theorem certPrime_2731 : Nat.Prime 2731 := by norm_num

private theorem certPrime_2 : Nat.Prime 2 := by norm_num

private theorem certPrime_5 : Nat.Prime 5 := by norm_num

private theorem certPrime_17 : Nat.Prime 17 := by norm_num

private theorem certPrime_257 : Nat.Prime 257 := by norm_num

private theorem certPrime_43691 : Nat.Prime 43691 := by
  apply lucas_primality 43691 ((6 : ℕ) : ZMod 43691)
  · change (6 : ZMod 43691) ^ 43690 = 1
    reduce_mod_char
  · intro q hq hd
    rw [show (43691 : ℕ) - 1 = 2 ^ 1 * (5 ^ 1 * (17 ^ 1 * (257 ^ 1))) by norm_num] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with h0 | h1 | h2 | h3
    · have he := Nat.prime_eq_prime_of_dvd_pow hq certPrime_2 h0
      subst q
      change (6 : ZMod 43691) ^ 21845 ≠ 1
      reduce_mod_char <;> decide
    · have he := Nat.prime_eq_prime_of_dvd_pow hq certPrime_5 h1
      subst q
      change (6 : ZMod 43691) ^ 8738 ≠ 1
      reduce_mod_char <;> decide
    · have he := Nat.prime_eq_prime_of_dvd_pow hq certPrime_17 h2
      subst q
      change (6 : ZMod 43691) ^ 2570 ≠ 1
      reduce_mod_char <;> decide
    · have he := Nat.prime_eq_prime_of_dvd_pow hq certPrime_257 h3
      subst q
      change (6 : ZMod 43691) ^ 170 ≠ 1
      reduce_mod_char <;> decide

private theorem certPrime_7 : Nat.Prime 7 := by norm_num

private theorem certPrime_19 : Nat.Prime 19 := by norm_num

private theorem certPrime_73 : Nat.Prime 73 := by norm_num

private theorem certPrime_174763 : Nat.Prime 174763 := by
  apply lucas_primality 174763 ((17 : ℕ) : ZMod 174763)
  · change (17 : ZMod 174763) ^ 174762 = 1
    reduce_mod_char
  · intro q hq hd
    rw [show (174763 : ℕ) - 1 = 2 ^ 1 * (3 ^ 2 * (7 ^ 1 * (19 ^ 1 * (73 ^ 1)))) by norm_num] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with h0 | h1 | h2 | h3 | h4
    · have he := Nat.prime_eq_prime_of_dvd_pow hq certPrime_2 h0
      subst q
      change (17 : ZMod 174763) ^ 87381 ≠ 1
      reduce_mod_char <;> decide
    · have he := Nat.prime_eq_prime_of_dvd_pow hq certPrime_3 h1
      subst q
      change (17 : ZMod 174763) ^ 58254 ≠ 1
      reduce_mod_char <;> decide
    · have he := Nat.prime_eq_prime_of_dvd_pow hq certPrime_7 h2
      subst q
      change (17 : ZMod 174763) ^ 24966 ≠ 1
      reduce_mod_char <;> decide
    · have he := Nat.prime_eq_prime_of_dvd_pow hq certPrime_19 h3
      subst q
      change (17 : ZMod 174763) ^ 9198 ≠ 1
      reduce_mod_char <;> decide
    · have he := Nat.prime_eq_prime_of_dvd_pow hq certPrime_73 h4
      subst q
      change (17 : ZMod 174763) ^ 2394 ≠ 1
      reduce_mod_char <;> decide

private theorem certPrime_23 : Nat.Prime 23 := by norm_num

private theorem certPrime_89 : Nat.Prime 89 := by norm_num

private theorem certPrime_2796203 : Nat.Prime 2796203 := by
  apply lucas_primality 2796203 ((5 : ℕ) : ZMod 2796203)
  · change (5 : ZMod 2796203) ^ 2796202 = 1
    reduce_mod_char
  · intro q hq hd
    rw [show (2796203 : ℕ) - 1 = 2 ^ 1 * (23 ^ 1 * (89 ^ 1 * (683 ^ 1))) by norm_num] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with h0 | h1 | h2 | h3
    · have he := Nat.prime_eq_prime_of_dvd_pow hq certPrime_2 h0
      subst q
      change (5 : ZMod 2796203) ^ 1398101 ≠ 1
      reduce_mod_char <;> decide
    · have he := Nat.prime_eq_prime_of_dvd_pow hq certPrime_23 h1
      subst q
      change (5 : ZMod 2796203) ^ 121574 ≠ 1
      reduce_mod_char <;> decide
    · have he := Nat.prime_eq_prime_of_dvd_pow hq certPrime_89 h2
      subst q
      change (5 : ZMod 2796203) ^ 31418 ≠ 1
      reduce_mod_char <;> decide
    · have he := Nat.prime_eq_prime_of_dvd_pow hq certPrime_683 h3
      subst q
      change (5 : ZMod 2796203) ^ 4094 ≠ 1
      reduce_mod_char <;> decide

private theorem certPrime_31 : Nat.Prime 31 := by norm_num

private theorem certPrime_151 : Nat.Prime 151 := by norm_num

private theorem certPrime_331 : Nat.Prime 331 := by norm_num

private theorem certPrime_715827883 : Nat.Prime 715827883 := by
  apply lucas_primality 715827883 ((5 : ℕ) : ZMod 715827883)
  · change (5 : ZMod 715827883) ^ 715827882 = 1
    reduce_mod_char
  · intro q hq hd
    rw [show (715827883 : ℕ) - 1 = 2 ^ 1 * (3 ^ 1 * (7 ^ 1 * (11 ^ 1 * (31 ^ 1 * (151 ^ 1 * (331 ^ 1)))))) by norm_num] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with h0 | h1 | h2 | h3 | h4 | h5 | h6
    · have he := Nat.prime_eq_prime_of_dvd_pow hq certPrime_2 h0
      subst q
      change (5 : ZMod 715827883) ^ 357913941 ≠ 1
      reduce_mod_char <;> decide
    · have he := Nat.prime_eq_prime_of_dvd_pow hq certPrime_3 h1
      subst q
      change (5 : ZMod 715827883) ^ 238609294 ≠ 1
      reduce_mod_char <;> decide
    · have he := Nat.prime_eq_prime_of_dvd_pow hq certPrime_7 h2
      subst q
      change (5 : ZMod 715827883) ^ 102261126 ≠ 1
      reduce_mod_char <;> decide
    · have he := Nat.prime_eq_prime_of_dvd_pow hq certPrime_11 h3
      subst q
      change (5 : ZMod 715827883) ^ 65075262 ≠ 1
      reduce_mod_char <;> decide
    · have he := Nat.prime_eq_prime_of_dvd_pow hq certPrime_31 h4
      subst q
      change (5 : ZMod 715827883) ^ 23091222 ≠ 1
      reduce_mod_char <;> decide
    · have he := Nat.prime_eq_prime_of_dvd_pow hq certPrime_151 h5
      subst q
      change (5 : ZMod 715827883) ^ 4740582 ≠ 1
      reduce_mod_char <;> decide
    · have he := Nat.prime_eq_prime_of_dvd_pow hq certPrime_331 h6
      subst q
      change (5 : ZMod 715827883) ^ 2162622 ≠ 1
      reduce_mod_char <;> decide

private theorem certPrime_127 : Nat.Prime 127 := by norm_num

private theorem certPrime_337 : Nat.Prime 337 := by norm_num

private theorem certPrime_5419 : Nat.Prime 5419 := by norm_num

private theorem certPrime_2932031007403 : Nat.Prime 2932031007403 := by
  apply lucas_primality 2932031007403 ((3 : ℕ) : ZMod 2932031007403)
  · change (3 : ZMod 2932031007403) ^ 2932031007402 = 1
    reduce_mod_char
  · intro q hq hd
    rw [show (2932031007403 : ℕ) - 1 = 2 ^ 1 * (3 ^ 1 * (7 ^ 2 * (43 ^ 1 * (127 ^ 1 * (337 ^ 1 * (5419 ^ 1)))))) by norm_num] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with h0 | h1 | h2 | h3 | h4 | h5 | h6
    · have he := Nat.prime_eq_prime_of_dvd_pow hq certPrime_2 h0
      subst q
      change (3 : ZMod 2932031007403) ^ 1466015503701 ≠ 1
      reduce_mod_char <;> decide
    · have he := Nat.prime_eq_prime_of_dvd_pow hq certPrime_3 h1
      subst q
      change (3 : ZMod 2932031007403) ^ 977343669134 ≠ 1
      reduce_mod_char <;> decide
    · have he := Nat.prime_eq_prime_of_dvd_pow hq certPrime_7 h2
      subst q
      change (3 : ZMod 2932031007403) ^ 418861572486 ≠ 1
      reduce_mod_char <;> decide
    · have he := Nat.prime_eq_prime_of_dvd_pow hq certPrime_43 h3
      subst q
      change (3 : ZMod 2932031007403) ^ 68186767614 ≠ 1
      reduce_mod_char <;> decide
    · have he := Nat.prime_eq_prime_of_dvd_pow hq certPrime_127 h4
      subst q
      change (3 : ZMod 2932031007403) ^ 23086858326 ≠ 1
      reduce_mod_char <;> decide
    · have he := Nat.prime_eq_prime_of_dvd_pow hq certPrime_337 h5
      subst q
      change (3 : ZMod 2932031007403) ^ 8700388746 ≠ 1
      reduce_mod_char <;> decide
    · have he := Nat.prime_eq_prime_of_dvd_pow hq certPrime_5419 h6
      subst q
      change (3 : ZMod 2932031007403) ^ 541064958 ≠ 1
      reduce_mod_char <;> decide

theorem SharpBounds.target_bound : SharpBounds.B24WagstaffSmallPrimesWitnessBound (10 : ℝ) := by
  refine ⟨({3, 5, 7, 11, 13, 17, 19, 23, 31, 43} : Finset ℕ), ?_, ?_⟩
  · have hc : ({3, 5, 7, 11, 13, 17, 19, 23, 31, 43} : Finset ℕ).card = 10 := by decide
    rw [hc]
    norm_num
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, by decide, certPrime_3⟩
    · exact ⟨by decide, by decide, certPrime_11⟩
    · exact ⟨by decide, by decide, certPrime_43⟩
    · exact ⟨by decide, by decide, certPrime_683⟩
    · exact ⟨by decide, by decide, certPrime_2731⟩
    · exact ⟨by decide, by decide, certPrime_43691⟩
    · exact ⟨by decide, by decide, certPrime_174763⟩
    · exact ⟨by decide, by decide, certPrime_2796203⟩
    · exact ⟨by decide, by decide, certPrime_715827883⟩
    · exact ⟨by decide, by decide, certPrime_2932031007403⟩

#print axioms SharpBounds.target_bound
