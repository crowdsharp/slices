import WagstaffNewMersenneDag.Specs
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.IntervalCases

open scoped Classical

namespace WagstaffNewMersenneDag.NewMersennePrefixShard31

/- The Wagstaff-side Lucas certificates are adapted from the kernel-accepted
   CrowdSharp record #32430, b24-wagstaff-small-primes-witness. -/

private theorem certPrime_3 : Nat.Prime 3 := by norm_num

private theorem certPrime_11 : Nat.Prime 11 := by norm_num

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
    · obtain rfl := Nat.prime_eq_prime_of_dvd_pow hq certPrime_2 h0
      change (6 : ZMod 43691) ^ 21845 ≠ 1
      reduce_mod_char <;> decide
    · obtain rfl := Nat.prime_eq_prime_of_dvd_pow hq certPrime_5 h1
      change (6 : ZMod 43691) ^ 8738 ≠ 1
      reduce_mod_char <;> decide
    · obtain rfl := Nat.prime_eq_prime_of_dvd_pow hq certPrime_17 h2
      change (6 : ZMod 43691) ^ 2570 ≠ 1
      reduce_mod_char <;> decide
    · obtain rfl := Nat.prime_eq_prime_of_dvd_pow hq certPrime_257 h3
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
    · obtain rfl := Nat.prime_eq_prime_of_dvd_pow hq certPrime_2 h0
      change (17 : ZMod 174763) ^ 87381 ≠ 1
      reduce_mod_char <;> decide
    · obtain rfl := Nat.prime_eq_prime_of_dvd_pow hq certPrime_3 h1
      change (17 : ZMod 174763) ^ 58254 ≠ 1
      reduce_mod_char <;> decide
    · obtain rfl := Nat.prime_eq_prime_of_dvd_pow hq certPrime_7 h2
      change (17 : ZMod 174763) ^ 24966 ≠ 1
      reduce_mod_char <;> decide
    · obtain rfl := Nat.prime_eq_prime_of_dvd_pow hq certPrime_19 h3
      change (17 : ZMod 174763) ^ 9198 ≠ 1
      reduce_mod_char <;> decide
    · obtain rfl := Nat.prime_eq_prime_of_dvd_pow hq certPrime_73 h4
      change (17 : ZMod 174763) ^ 2394 ≠ 1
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
    · obtain rfl := Nat.prime_eq_prime_of_dvd_pow hq certPrime_2 h0
      change (5 : ZMod 715827883) ^ 357913941 ≠ 1
      reduce_mod_char <;> decide
    · obtain rfl := Nat.prime_eq_prime_of_dvd_pow hq certPrime_3 h1
      change (5 : ZMod 715827883) ^ 238609294 ≠ 1
      reduce_mod_char <;> decide
    · obtain rfl := Nat.prime_eq_prime_of_dvd_pow hq certPrime_7 h2
      change (5 : ZMod 715827883) ^ 102261126 ≠ 1
      reduce_mod_char <;> decide
    · obtain rfl := Nat.prime_eq_prime_of_dvd_pow hq certPrime_11 h3
      change (5 : ZMod 715827883) ^ 65075262 ≠ 1
      reduce_mod_char <;> decide
    · obtain rfl := Nat.prime_eq_prime_of_dvd_pow hq certPrime_31 h4
      change (5 : ZMod 715827883) ^ 23091222 ≠ 1
      reduce_mod_char <;> decide
    · obtain rfl := Nat.prime_eq_prime_of_dvd_pow hq certPrime_151 h5
      change (5 : ZMod 715827883) ^ 4740582 ≠ 1
      reduce_mod_char <;> decide
    · obtain rfl := Nat.prime_eq_prime_of_dvd_pow hq certPrime_331 h6
      change (5 : ZMod 715827883) ^ 2162622 ≠ 1
      reduce_mod_char <;> decide

theorem new_mersenne_prefix_31_ok : WagstaffNewMersenneDag.Specs.NewMersennePrefixShard31Spec := by
  intro p hlo hhi hp hs
  have only : p = 5 ∨ p = 7 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 31 := by
    obtain ⟨k, hk⟩ := hs
    have hcap : k ≤ 5 := by
      by_contra! hb
      have h2 := Nat.pow_le_pow_right (by decide : 0 < 2) (show 6 ≤ k from hb)
      have h4 := Nat.pow_le_pow_right (by decide : 0 < 4) (show 6 ≤ k from hb)
      norm_num at h2 h4
      rcases hk with h | h | h | h <;> omega
    interval_cases k <;> rcases hk with h | h | h | h
    all_goals first | omega | (exfalso; rw [h] at hp; norm_num at hp)
  rcases only with rfl | rfl | rfl | rfl | rfl | rfl
  · change Nat.Prime (mersenne 5) ↔ Nat.Prime 11
    refine ⟨fun _ => certPrime_11, fun _ => ?_⟩
    exact lucas_lehmer_sufficiency 5 (by decide) (by norm_num)
  · change Nat.Prime (mersenne 7) ↔ Nat.Prime 43
    refine ⟨fun _ => by norm_num, fun _ => ?_⟩
    exact lucas_lehmer_sufficiency 7 (by decide) (by norm_num)
  · change Nat.Prime (mersenne 13) ↔ Nat.Prime 2731
    refine ⟨fun _ => certPrime_2731, fun _ => ?_⟩
    exact lucas_lehmer_sufficiency 13 (by decide) (by norm_num)
  · change Nat.Prime (mersenne 17) ↔ Nat.Prime 43691
    refine ⟨fun _ => certPrime_43691, fun _ => ?_⟩
    exact lucas_lehmer_sufficiency 17 (by decide) (by norm_num)
  · change Nat.Prime (mersenne 19) ↔ Nat.Prime 174763
    refine ⟨fun _ => certPrime_174763, fun _ => ?_⟩
    exact lucas_lehmer_sufficiency 19 (by decide) (by norm_num)
  · change Nat.Prime (mersenne 31) ↔ Nat.Prime 715827883
    refine ⟨fun _ => certPrime_715827883, fun _ => ?_⟩
    exact lucas_lehmer_sufficiency 31 (by decide) (by norm_num)

end WagstaffNewMersenneDag.NewMersennePrefixShard31
