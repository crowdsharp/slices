/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.PalindromicPrimeVerifiedDigitLengthBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : PalindromicPrimeVerifiedDigitLengthBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pa/palindromic-prime-verified-digit-length/ (exclude .lake/) -/

import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.Primality.Lucas
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Basic.Real.Basic

open scoped Classical

namespace SharpBounds

/-- Open-Problem Frontier Constant — Largest Odd Decimal Digit-Length L With a Lean-Certified Base-10 Palindromic Prime (L ≥ C, or Count Across Lengths) (`palindromic-prime-verified-digit-length`):
    Largest decimal digit length C for which a base-10 palindromic prime is certified in Lean 4. -/
def PalindromicPrimeVerifiedDigitLengthBound (C : ℝ) : Prop :=
  ∃ p : ℕ, Nat.Prime p ∧
    (Nat.digits 10 p).reverse = Nat.digits 10 p ∧
    C ≤ ((Nat.digits 10 p).length : ℝ)

private theorem prime11177 : Nat.Prime 11177 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 3)
    (factorization := [(2,3), (11,1), (127,1)])
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime405373 : Nat.Prime 405373 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 2)
    (factorization := [(2,2), (3,1), (11,1), (37,1), (83,1)])
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime2432239 : Nat.Prime 2432239 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 3)
    (factorization := [(2,1), (3,1), (405373,1)])
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime405373
  · decide +kernel

private theorem prime38585039497 : Nat.Prime 38585039497 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 15)
    (factorization := [(2,3), (3,1), (661,1), (2432239,1)])
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime2432239
  · decide +kernel

private theorem prime1389061421893 : Nat.Prime 1389061421893 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 5)
    (factorization := [(2,2), (3,2), (38585039497,1)])
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime38585039497
  · decide +kernel

private theorem prime1000000000000000109010000000000000001 : Nat.Prime 1000000000000000109010000000000000001 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 7)
    (factorization := [(2,16), (3,1), (5,16), (19,1), (113,1), (11177,1), (1389061421893,1)])
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime11177
    · exact prime1389061421893
  · decide +kernel

theorem verified_digit_length :
    (Nat.digits 10 1000000000000000109010000000000000001).length = 37 := by decide +kernel

theorem target_bound : PalindromicPrimeVerifiedDigitLengthBound 37 := by
  refine ⟨1000000000000000109010000000000000001, prime1000000000000000109010000000000000001, ?_, ?_⟩
  · decide +kernel
  · rw [verified_digit_length]
    norm_num

theorem candidate_is_prime : Nat.Prime 1000000000000000109010000000000000001 :=
  prime1000000000000000109010000000000000001

#print axioms candidate_is_prime
#print axioms verified_digit_length

#print axioms target_bound

end SharpBounds
