/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.PalindromicPrimeVerifiedDigitLengthBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : PalindromicPrimeVerifiedDigitLengthBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under pa/palindromic-prime-verified-digit-length/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Tactic.Primality.Lucas
import Mathlib.Tactic.NormNum.Prime

private theorem checkedPrime28669 : Nat.Prime 28669 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 6)
    (factorization := [(2, 2), (3, 1), (2389, 1)]) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num

private theorem checkedPrime5504449 : Nat.Prime 5504449 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 7)
    (factorization := [(2, 6), (3, 1), (28669, 1)]) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact by norm_num
  · exact by norm_num
  · exact checkedPrime28669

private theorem checkedPrime66053389 : Nat.Prime 66053389 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 2)
    (factorization := [(2, 2), (3, 1), (5504449, 1)]) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact by norm_num
  · exact by norm_num
  · exact checkedPrime5504449

private theorem checkedPrime466594129 : Nat.Prime 466594129 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 29)
    (factorization := [(2, 4), (3, 3), (7, 1), (11, 1), (13, 2), (83, 1)]) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num

private theorem checkedPrime73421 : Nat.Prime 73421 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 2)
    (factorization := [(2, 2), (5, 1), (3671, 1)]) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num

private theorem checkedPrime17077 : Nat.Prime 17077 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 2)
    (factorization := [(2, 2), (3, 1), (1423, 1)]) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num

private theorem checkedPrime1092929 : Nat.Prime 1092929 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 3)
    (factorization := [(2, 6), (17077, 1)]) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact by norm_num
  · exact checkedPrime17077

private theorem checkedPrime20029 : Nat.Prime 20029 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 2)
    (factorization := [(2, 2), (3, 1), (1669, 1)]) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num

private theorem checkedPrime1161683 : Nat.Prime 1161683 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 2)
    (factorization := [(2, 1), (29, 1), (20029, 1)]) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact by norm_num
  · exact by norm_num
  · exact checkedPrime20029

private theorem checkedPrime1341757 : Nat.Prime 1341757 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 2)
    (factorization := [(2, 2), (3, 2), (13, 1), (47, 1), (61, 1)]) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num

private theorem checkedPrime13417571 : Nat.Prime 13417571 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 2)
    (factorization := [(2, 1), (5, 1), (1341757, 1)]) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact by norm_num
  · exact by norm_num
  · exact checkedPrime1341757

private theorem checkedPrime88657 : Nat.Prime 88657 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 5)
    (factorization := [(2, 4), (3, 1), (1847, 1)]) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num

private theorem checkedPrime3198133 : Nat.Prime 3198133 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 2)
    (factorization := [(2, 2), (3, 2), (7, 4), (37, 1)]) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num

private theorem checkedPrime482873 : Nat.Prime 482873 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 3)
    (factorization := [(2, 3), (13, 1), (4643, 1)]) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num

private theorem checkedPrime15451937 : Nat.Prime 15451937 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 3)
    (factorization := [(2, 5), (482873, 1)]) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact by norm_num
  · exact checkedPrime482873

private theorem checkedPrime113911043128166361923 : Nat.Prime 113911043128166361923 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 2)
    (factorization := [(2, 1), (13, 1), (88657, 1), (3198133, 1), (15451937, 1)]) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact by norm_num
  · exact by norm_num
  · exact checkedPrime88657
  · exact checkedPrime3198133
  · exact checkedPrime15451937

private theorem checkedPrime95229632055147078567629 : Nat.Prime 95229632055147078567629 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 2)
    (factorization := [(2, 2), (11, 1), (19, 1), (113911043128166361923, 1)]) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact checkedPrime113911043128166361923

private theorem checkedPrime28568889616544123570288701 : Nat.Prime 28568889616544123570288701 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 7)
    (factorization := [(2, 2), (3, 1), (5, 2), (95229632055147078567629, 1)]) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact checkedPrime95229632055147078567629

private theorem checkedPrime17812090309757620226325998180275220443721 : Nat.Prime 17812090309757620226325998180275220443721 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 3)
    (factorization := [(2, 3), (5, 1), (1161683, 1), (13417571, 1), (28568889616544123570288701, 1)]) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact by norm_num
  · exact by norm_num
  · exact checkedPrime1161683
  · exact checkedPrime13417571
  · exact checkedPrime28568889616544123570288701

private theorem checkedPrime1175597960444002934937515879898164549285587 : Nat.Prime 1175597960444002934937515879898164549285587 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 5)
    (factorization := [(2, 1), (3, 1), (11, 1), (17812090309757620226325998180275220443721, 1)]) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact checkedPrime17812090309757620226325998180275220443721

private theorem checkedPrime319794335799144505476183780461630313049339718461041452371 : Nat.Prime 319794335799144505476183780461630313049339718461041452371 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 2)
    (factorization := [(2, 1), (3, 1), (5, 1), (113, 1), (73421, 1), (1092929, 1), (1175597960444002934937515879898164549285587, 1)]) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact checkedPrime73421
  · exact checkedPrime1092929
  · exact checkedPrime1175597960444002934937515879898164549285587

private theorem checkedPrime1000000000000000000000000000000000000000000000000000000000000000000000000640460000000000000000000000000000000000000000000000000000000000000000000000001 : Nat.Prime 1000000000000000000000000000000000000000000000000000000000000000000000000640460000000000000000000000000000000000000000000000000000000000000000000000001 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 23)
    (factorization := [(2, 74), (3, 1), (5, 73), (19, 1), (89, 1), (66053389, 1), (466594129, 1), (319794335799144505476183780461630313049339718461041452371, 1)]) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact checkedPrime66053389
  · exact checkedPrime466594129
  · exact checkedPrime319794335799144505476183780461630313049339718461041452371

open scoped Classical

namespace SharpBounds

/-- Open-Problem Frontier Constant — Largest Odd Decimal Digit-Length L With a Lean-Certified Base-10 Palindromic Prime (L ≥ C, or Count Across Lengths) (`palindromic-prime-verified-digit-length`):
    Largest decimal digit length C for which a base-10 palindromic prime is certified in Lean 4. -/
def PalindromicPrimeVerifiedDigitLengthBound (C : ℝ) : Prop :=
  ∃ p : ℕ, Nat.Prime p ∧
    (Nat.digits 10 p).reverse = Nat.digits 10 p ∧
    C ≤ ((Nat.digits 10 p).length : ℝ)

set_option maxRecDepth 4000 in
theorem target_bound : PalindromicPrimeVerifiedDigitLengthBound (151 : ℝ) := by
  refine ⟨1000000000000000000000000000000000000000000000000000000000000000000000000640460000000000000000000000000000000000000000000000000000000000000000000000001, checkedPrime1000000000000000000000000000000000000000000000000000000000000000000000000640460000000000000000000000000000000000000000000000000000000000000000000000001, ?_, ?_⟩
  · decide +kernel
  · have h : (Nat.digits 10 1000000000000000000000000000000000000000000000000000000000000000000000000640460000000000000000000000000000000000000000000000000000000000000000000000001).length = 151 := by decide +kernel
    rw [h]
    norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
