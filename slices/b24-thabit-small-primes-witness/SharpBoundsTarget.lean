/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (Active Frontier, preferred) or v4.19.0 (Archive)
   Required Export:  SharpBounds.target_bound (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit PR to:     https://github.com/crowdsharp/slices under slices/b24-thabit-small-primes-witness/ (exclude .lake/) -/

import Mathlib.Tactic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.NumberTheory.LucasPrimality
namespace SharpBounds

/-- Airtight Mathlib-bound spec: at least `K` distinct exponents `n` such that the Thābit number
    `3 · 2^n - 1` is prime (`K = 10` for `n ∈ {0,1,2,3,4,6,7,11,18,34}`). -/
def B24ThabitSmallPrimesWitnessBound (K : ℝ) : Prop :=
  ∃ S : Finset ℕ, K ≤ (S.card : ℝ) ∧ ∀ n ∈ S, (3 * 2 ^ n - 1).Prime

end SharpBounds

private theorem certPrime_2 : Nat.Prime 2 := by norm_num

private theorem certPrime_5 : Nat.Prime 5 := by norm_num

private theorem certPrime_11 : Nat.Prime 11 := by norm_num

private theorem certPrime_23 : Nat.Prime 23 := by norm_num

private theorem certPrime_47 : Nat.Prime 47 := by norm_num

private theorem certPrime_191 : Nat.Prime 191 := by norm_num

private theorem certPrime_383 : Nat.Prime 383 := by norm_num

private theorem certPrime_6143 : Nat.Prime 6143 := by norm_num

private theorem certPrime_3 : Nat.Prime 3 := by norm_num

private theorem certPrime_17 : Nat.Prime 17 := by norm_num

private theorem certPrime_257 : Nat.Prime 257 := by norm_num

private theorem certPrime_78643 : Nat.Prime 78643 := by
  apply lucas_primality 78643 ((11 : ℕ) : ZMod 78643)
  · change (11 : ZMod 78643) ^ 78642 = 1
    reduce_mod_char
  · intro q hq hd
    rw [show (78643 : ℕ) - 1 = 2 ^ 1 * (3 ^ 2 * (17 ^ 1 * (257 ^ 1))) by norm_num] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with h0 | h1 | h2 | h3
    · have he := Nat.prime_eq_prime_of_dvd_pow hq certPrime_2 h0
      subst q
      change (11 : ZMod 78643) ^ 39321 ≠ 1
      reduce_mod_char <;> decide
    · have he := Nat.prime_eq_prime_of_dvd_pow hq certPrime_3 h1
      subst q
      change (11 : ZMod 78643) ^ 26214 ≠ 1
      reduce_mod_char <;> decide
    · have he := Nat.prime_eq_prime_of_dvd_pow hq certPrime_17 h2
      subst q
      change (11 : ZMod 78643) ^ 4626 ≠ 1
      reduce_mod_char <;> decide
    · have he := Nat.prime_eq_prime_of_dvd_pow hq certPrime_257 h3
      subst q
      change (11 : ZMod 78643) ^ 306 ≠ 1
      reduce_mod_char <;> decide

private theorem certPrime_786431 : Nat.Prime 786431 := by
  apply lucas_primality 786431 ((14 : ℕ) : ZMod 786431)
  · change (14 : ZMod 786431) ^ 786430 = 1
    reduce_mod_char
  · intro q hq hd
    rw [show (786431 : ℕ) - 1 = 2 ^ 1 * (5 ^ 1 * (78643 ^ 1)) by norm_num] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with h0 | h1 | h2
    · have he := Nat.prime_eq_prime_of_dvd_pow hq certPrime_2 h0
      subst q
      change (14 : ZMod 786431) ^ 393215 ≠ 1
      reduce_mod_char <;> decide
    · have he := Nat.prime_eq_prime_of_dvd_pow hq certPrime_5 h1
      subst q
      change (14 : ZMod 786431) ^ 157286 ≠ 1
      reduce_mod_char <;> decide
    · have he := Nat.prime_eq_prime_of_dvd_pow hq certPrime_78643 h2
      subst q
      change (14 : ZMod 786431) ^ 10 ≠ 1
      reduce_mod_char <;> decide

private theorem certPrime_14939 : Nat.Prime 14939 := by norm_num

private theorem certPrime_896341 : Nat.Prime 896341 := by
  apply lucas_primality 896341 ((2 : ℕ) : ZMod 896341)
  · change (2 : ZMod 896341) ^ 896340 = 1
    reduce_mod_char
  · intro q hq hd
    rw [show (896341 : ℕ) - 1 = 2 ^ 2 * (3 ^ 1 * (5 ^ 1 * (14939 ^ 1))) by norm_num] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with h0 | h1 | h2 | h3
    · have he := Nat.prime_eq_prime_of_dvd_pow hq certPrime_2 h0
      subst q
      change (2 : ZMod 896341) ^ 448170 ≠ 1
      reduce_mod_char <;> decide
    · have he := Nat.prime_eq_prime_of_dvd_pow hq certPrime_3 h1
      subst q
      change (2 : ZMod 896341) ^ 298780 ≠ 1
      reduce_mod_char <;> decide
    · have he := Nat.prime_eq_prime_of_dvd_pow hq certPrime_5 h2
      subst q
      change (2 : ZMod 896341) ^ 179268 ≠ 1
      reduce_mod_char <;> decide
    · have he := Nat.prime_eq_prime_of_dvd_pow hq certPrime_14939 h3
      subst q
      change (2 : ZMod 896341) ^ 60 ≠ 1
      reduce_mod_char <;> decide

private theorem certPrime_1030792151 : Nat.Prime 1030792151 := by
  apply lucas_primality 1030792151 ((7 : ℕ) : ZMod 1030792151)
  · change (7 : ZMod 1030792151) ^ 1030792150 = 1
    reduce_mod_char
  · intro q hq hd
    rw [show (1030792151 : ℕ) - 1 = 2 ^ 1 * (5 ^ 2 * (23 ^ 1 * (896341 ^ 1))) by norm_num] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with h0 | h1 | h2 | h3
    · have he := Nat.prime_eq_prime_of_dvd_pow hq certPrime_2 h0
      subst q
      change (7 : ZMod 1030792151) ^ 515396075 ≠ 1
      reduce_mod_char <;> decide
    · have he := Nat.prime_eq_prime_of_dvd_pow hq certPrime_5 h1
      subst q
      change (7 : ZMod 1030792151) ^ 206158430 ≠ 1
      reduce_mod_char <;> decide
    · have he := Nat.prime_eq_prime_of_dvd_pow hq certPrime_23 h2
      subst q
      change (7 : ZMod 1030792151) ^ 44817050 ≠ 1
      reduce_mod_char <;> decide
    · have he := Nat.prime_eq_prime_of_dvd_pow hq certPrime_896341 h3
      subst q
      change (7 : ZMod 1030792151) ^ 1150 ≠ 1
      reduce_mod_char <;> decide

private theorem certPrime_51539607551 : Nat.Prime 51539607551 := by
  apply lucas_primality 51539607551 ((17 : ℕ) : ZMod 51539607551)
  · change (17 : ZMod 51539607551) ^ 51539607550 = 1
    reduce_mod_char
  · intro q hq hd
    rw [show (51539607551 : ℕ) - 1 = 2 ^ 1 * (5 ^ 2 * (1030792151 ^ 1)) by norm_num] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with h0 | h1 | h2
    · have he := Nat.prime_eq_prime_of_dvd_pow hq certPrime_2 h0
      subst q
      change (17 : ZMod 51539607551) ^ 25769803775 ≠ 1
      reduce_mod_char <;> decide
    · have he := Nat.prime_eq_prime_of_dvd_pow hq certPrime_5 h1
      subst q
      change (17 : ZMod 51539607551) ^ 10307921510 ≠ 1
      reduce_mod_char <;> decide
    · have he := Nat.prime_eq_prime_of_dvd_pow hq certPrime_1030792151 h2
      subst q
      change (17 : ZMod 51539607551) ^ 50 ≠ 1
      reduce_mod_char <;> decide

theorem SharpBounds.target_bound : SharpBounds.B24ThabitSmallPrimesWitnessBound (10 : ℝ) := by
  refine ⟨({0, 1, 2, 3, 4, 6, 7, 11, 18, 34} : Finset ℕ), ?_, ?_⟩
  · have hc : ({0, 1, 2, 3, 4, 6, 7, 11, 18, 34} : Finset ℕ).card = 10 := by decide
    rw [hc]
    norm_num
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certPrime_2
    · exact certPrime_5
    · exact certPrime_11
    · exact certPrime_23
    · exact certPrime_47
    · exact certPrime_191
    · exact certPrime_383
    · exact certPrime_6143
    · exact certPrime_786431
    · exact certPrime_51539607551

#print axioms SharpBounds.target_bound
