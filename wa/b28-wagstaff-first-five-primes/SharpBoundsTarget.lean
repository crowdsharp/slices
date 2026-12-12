/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under wa/b28-wagstaff-first-five-primes/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Primality.Lucas
import Mathlib.Tactic.NormNum.Prime

private theorem checkedPrime39551 : Nat.Prime 39551 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 7)
    (factorization := [(2, 1), (5, 2), (7, 1), (113, 1)]) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num

private theorem checkedPrime86171 : Nat.Prime 86171 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 7)
    (factorization := [(2, 1), (5, 1), (7, 1), (1231, 1)]) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num

private theorem checkedPrime110251 : Nat.Prime 110251 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 7)
    (factorization := [(2, 1), (3, 2), (5, 3), (7, 2)]) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num

private theorem checkedPrime122921 : Nat.Prime 122921 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 3)
    (factorization := [(2, 3), (5, 1), (7, 1), (439, 1)]) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num

private theorem checkedPrime268501 : Nat.Prime 268501 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 6)
    (factorization := [(2, 2), (3, 1), (5, 3), (179, 1)]) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num

private theorem checkedPrime7416361 : Nat.Prime 7416361 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 11)
    (factorization := [(2, 3), (3, 5), (5, 1), (7, 1), (109, 1)]) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num

private theorem checkedPrime47392381 : Nat.Prime 47392381 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 6)
    (factorization := [(2, 2), (3, 2), (5, 1), (7, 1), (29, 1), (1297, 1)]) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num

private theorem checkedPrime60816001 : Nat.Prime 60816001 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 29)
    (factorization := [(2, 7), (3, 1), (5, 3), (7, 1), (181, 1)]) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num

private theorem checkedPrime14537 : Nat.Prime 14537 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 3)
    (factorization := [(2, 3), (23, 1), (79, 1)]) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num

private theorem checkedPrime523333 : Nat.Prime 523333 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 5)
    (factorization := [(2, 2), (3, 2), (14537, 1)]) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact by norm_num
  · exact by norm_num
  · exact checkedPrime14537

private theorem checkedPrime347833278451 : Nat.Prime 347833278451 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 3)
    (factorization := [(2, 1), (3, 2), (5, 2), (7, 1), (211, 1), (523333, 1)]) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact checkedPrime523333

private theorem checkedPrime640837 : Nat.Prime 640837 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 6)
    (factorization := [(2, 2), (3, 2), (7, 1), (2543, 1)]) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num

private theorem checkedPrime34010032331525251 : Nat.Prime 34010032331525251 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 3)
    (factorization := [(2, 1), (3, 1), (5, 3), (7, 1), (11, 1), (13, 1), (223, 1), (317, 1), (640837, 1)]) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact checkedPrime640837

private theorem checkedPrime261389 : Nat.Prime 261389 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 2)
    (factorization := [(2, 2), (101, 1), (647, 1)]) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num

private theorem checkedPrime15319 : Nat.Prime 15319 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 3)
    (factorization := [(2, 1), (3, 2), (23, 1), (37, 1)]) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num

private theorem checkedPrime1330332599 : Nat.Prime 1330332599 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 7)
    (factorization := [(2, 1), (7, 1), (6203, 1), (15319, 1)]) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact checkedPrime15319

private theorem checkedPrime535347624791488552837151 : Nat.Prime 535347624791488552837151 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 7)
    (factorization := [(2, 1), (5, 2), (7, 1), (97, 1), (137, 1), (331, 1), (261389, 1), (1330332599, 1)]) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact checkedPrime261389
  · exact checkedPrime1330332599

private theorem checkedPrime2268671 : Nat.Prime 2268671 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 11)
    (factorization := [(2, 1), (5, 1), (29, 1), (7823, 1)]) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num

private theorem checkedPrime2572373 : Nat.Prime 2572373 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 2)
    (factorization := [(2, 2), (11, 1), (17, 1), (19, 1), (181, 1)]) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num

private theorem checkedPrime199416596687197 : Nat.Prime 199416596687197 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 11)
    (factorization := [(2, 2), (3, 1), (7, 2), (29, 1), (1871, 1), (2309, 1), (2707, 1)]) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num

private theorem checkedPrime2430065924693517198550322751963101 : Nat.Prime 2430065924693517198550322751963101 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 10)
    (factorization := [(2, 2), (5, 2), (7, 1), (19, 1), (157, 1), (2268671, 1), (2572373, 1), (199416596687197, 1)]) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact checkedPrime2268671
  · exact checkedPrime2572373
  · exact checkedPrime199416596687197

private theorem checkedPrime54667 : Nat.Prime 54667 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 2)
    (factorization := [(2, 1), (3, 2), (3037, 1)]) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num

private theorem checkedPrime5466701 : Nat.Prime 5466701 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 2)
    (factorization := [(2, 2), (5, 2), (54667, 1)]) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact by norm_num
  · exact by norm_num
  · exact checkedPrime54667

private theorem checkedPrime15331 : Nat.Prime 15331 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 2)
    (factorization := [(2, 1), (3, 1), (5, 1), (7, 1), (73, 1)]) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num

private theorem checkedPrime16097887283 : Nat.Prime 16097887283 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 2)
    (factorization := [(2, 1), (17, 1), (89, 1), (347, 1), (15331, 1)]) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact checkedPrime15331

private theorem checkedPrime352009346031453533 : Nat.Prime 352009346031453533 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 2)
    (factorization := [(2, 2), (5466701, 1), (16097887283, 1)]) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact by norm_num
  · exact checkedPrime5466701
  · exact checkedPrime16097887283

private theorem checkedPrime13101787859290700498261 : Nat.Prime 13101787859290700498261 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 3)
    (factorization := [(2, 2), (5, 1), (1861, 1), (352009346031453533, 1)]) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact checkedPrime352009346031453533

private theorem checkedPrime1038213793447841940908293355871461401 : Nat.Prime 1038213793447841940908293355871461401 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 37)
    (factorization := [(2, 3), (3, 4), (5, 2), (7, 1), (11, 1), (31, 1), (41, 1), (151, 1), (331, 1), (13101787859290700498261, 1)]) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact checkedPrime13101787859290700498261

private theorem checkedPrime3506757267698915671493993255253419110366893201882115906332187268712488102864720548075777690851725634151321979237452145142012954833455869242085209847101253899970149114085629732127775838589548478180862167823854251 : Nat.Prime 3506757267698915671493993255253419110366893201882115906332187268712488102864720548075777690851725634151321979237452145142012954833455869242085209847101253899970149114085629732127775838589548478180862167823854251 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 7)
    (factorization := [(2, 1), (5, 3), (11, 1), (29, 1), (31, 1), (41, 1), (43, 1), (71, 1), (101, 1), (113, 1), (127, 1), (251, 1), (281, 1), (601, 1), (701, 1), (1051, 1), (1801, 1), (4051, 1), (8101, 1), (39551, 1), (86171, 1), (110251, 1), (122921, 1), (268501, 1), (7416361, 1), (47392381, 1), (60816001, 1), (347833278451, 1), (34010032331525251, 1), (535347624791488552837151, 1), (2430065924693517198550322751963101, 1), (1038213793447841940908293355871461401, 1)]) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact checkedPrime39551
  · exact checkedPrime86171
  · exact checkedPrime110251
  · exact checkedPrime122921
  · exact checkedPrime268501
  · exact checkedPrime7416361
  · exact checkedPrime47392381
  · exact checkedPrime60816001
  · exact checkedPrime347833278451
  · exact checkedPrime34010032331525251
  · exact checkedPrime535347624791488552837151
  · exact checkedPrime2430065924693517198550322751963101
  · exact checkedPrime1038213793447841940908293355871461401

namespace SharpBounds

/-- Largest odd prime exponent `p ≥ C` certified in Lean 4 for which the Wagstaff number `(2^p + 1) / 3`
    is prime (`p = 23` gives `2,796,203`, higher primes `p = 31, 43, 61, 79, ...` advance the record). -/
def target_pred (C : ℝ) : Prop :=
  ∃ p : ℕ, Nat.Prime p ∧ 3 ≤ p ∧ C ≤ (p : ℝ) ∧ Nat.Prime ((2 ^ p + 1) / 3)

set_option maxRecDepth 4000 in
theorem target_bound : target_pred (701 : ℝ) := by
  refine ⟨701, by norm_num, by norm_num, le_rfl, ?_⟩
  rw [show ((2 ^ 701 + 1) / 3 : ℕ) = 3506757267698915671493993255253419110366893201882115906332187268712488102864720548075777690851725634151321979237452145142012954833455869242085209847101253899970149114085629732127775838589548478180862167823854251 by decide +kernel]
  exact checkedPrime3506757267698915671493993255253419110366893201882115906332187268712488102864720548075777690851725634151321979237452145142012954833455869242085209847101253899970149114085629732127775838589548478180862167823854251

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
