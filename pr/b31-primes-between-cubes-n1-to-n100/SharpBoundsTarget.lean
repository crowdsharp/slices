/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pr/b31-primes-between-cubes-n1-to-n100/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Primality.Lucas

namespace SharpBounds

/-- Verified prefix `[1, C]` where every cubic interval `(n³, (n+1)³)` contains a prime. -/
def target_pred (C : ℝ) : Prop :=
  1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ C → ∃ p : ℕ, Nat.Prime p ∧ n ^ 3 < p ∧ p < (n + 1) ^ 3

end SharpBounds

/- The table below is generated from explicit Lucas certificates and interval witnesses. -/
namespace SharpBounds

private def PrimeInCube (n : ℕ) : Prop :=
  ∃ p : ℕ, n ^ 3 < p ∧ p < (n + 1) ^ 3 ∧ Nat.Prime p

private def CertifiedRange (first endExclusive : ℕ) : Prop :=
  ∀ n : ℕ, first ≤ n → n < endExclusive → PrimeInCube n

private theorem rangeEmpty (n : ℕ) : CertifiedRange n n :=
  fun _ hlo hhi => (not_le_of_gt hhi hlo).elim

private theorem rangeCons (n e p : ℕ) (hp : Nat.Prime p)
    (hlo : n ^ 3 < p) (hhi : p < (n + 1) ^ 3)
    (rest : CertifiedRange (n + 1) e) : CertifiedRange n e := by
  intro m hnm hme
  rcases eq_or_lt_of_le hnm with rfl | hlt
  · exact ⟨p, hlo, hhi, hp⟩
  · exact rest m hlt hme

private theorem rangeJoin {a b c : ℕ} (first : CertifiedRange a b)
    (second : CertifiedRange b c) : CertifiedRange a c := by
  intro n hna hnc
  by_cases h : n < b
  · exact first n hna h
  · exact second n (Nat.le_of_not_gt h) hnc

open Mathlib.Tactic.Primality in
private theorem lucasRow {p root : ℕ} {factors : List (ℕ × ℕ)}
    (h : ∀ f ∈ factors, f.1.Prime) (cert : lucasCheck p root factors = true) :
    p.Prime :=
  prime_of_lucasCheck h cert

private theorem prime_5 : Nat.Prime 5 :=
  lucasRow (root := 2) (factors := [(2, 2)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_nil _⟩) (by decide +kernel)

private theorem prime_11 : Nat.Prime 11 :=
  lucasRow (root := 2) (factors := [(2, 1), (5, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_3 : Nat.Prime 3 :=
  lucasRow (root := 2) (factors := [(2, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_nil _⟩) (by decide +kernel)

private theorem prime_7 : Nat.Prime 7 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_29 : Nat.Prime 29 :=
  lucasRow (root := 2) (factors := [(2, 2), (7, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_67 : Nat.Prime 67 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 1), (11, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_127 : Nat.Prime 127 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 2), (7, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_37 : Nat.Prime 37 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 2)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_223 : Nat.Prime 223 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (37, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_37, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_43 : Nat.Prime 43 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (7, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_173 : Nat.Prime 173 :=
  lucasRow (root := 2) (factors := [(2, 2), (43, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_43, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_347 : Nat.Prime 347 :=
  lucasRow (root := 2) (factors := [(2, 1), (173, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_173, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_13 : Nat.Prime 13 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_521 : Nat.Prime 521 :=
  lucasRow (root := 3) (factors := [(2, 3), (5, 1), (13, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_61 : Nat.Prime 61 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 1), (5, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_733 : Nat.Prime 733 :=
  lucasRow (root := 6) (factors := [(2, 2), (3, 1), (61, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_61, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_1009 : Nat.Prime 1009 :=
  lucasRow (root := 11) (factors := [(2, 4), (3, 2), (7, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_17 : Nat.Prime 17 :=
  lucasRow (root := 3) (factors := [(2, 4)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_nil _⟩) (by decide +kernel)

private theorem prime_1361 : Nat.Prime 1361 :=
  lucasRow (root := 3) (factors := [(2, 4), (5, 1), (17, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_433 : Nat.Prime 433 :=
  lucasRow (root := 5) (factors := [(2, 4), (3, 3)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_1733 : Nat.Prime 1733 :=
  lucasRow (root := 2) (factors := [(2, 2), (433, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_433, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_367 : Nat.Prime 367 :=
  lucasRow (root := 6) (factors := [(2, 1), (3, 1), (61, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_61, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_2203 : Nat.Prime 2203 :=
  lucasRow (root := 5) (factors := [(2, 1), (3, 1), (367, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_367, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_19 : Nat.Prime 19 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 2)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_229 : Nat.Prime 229 :=
  lucasRow (root := 6) (factors := [(2, 2), (3, 1), (19, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_2749 : Nat.Prime 2749 :=
  lucasRow (root := 6) (factors := [(2, 2), (3, 1), (229, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_229, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_3389 : Nat.Prime 3389 :=
  lucasRow (root := 3) (factors := [(2, 2), (7, 1), (11, 2)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_31 : Nat.Prime 31 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (5, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_683 : Nat.Prime 683 :=
  lucasRow (root := 5) (factors := [(2, 1), (11, 1), (31, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_31, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_4099 : Nat.Prime 4099 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 1), (683, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_683, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_307 : Nat.Prime 307 :=
  lucasRow (root := 5) (factors := [(2, 1), (3, 2), (17, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_1229 : Nat.Prime 1229 :=
  lucasRow (root := 2) (factors := [(2, 2), (307, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_307, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_2459 : Nat.Prime 2459 :=
  lucasRow (root := 2) (factors := [(2, 1), (1229, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_1229, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_4919 : Nat.Prime 4919 :=
  lucasRow (root := 13) (factors := [(2, 1), (2459, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_2459, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_23 : Nat.Prime 23 :=
  lucasRow (root := 5) (factors := [(2, 1), (11, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_139 : Nat.Prime 139 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 1), (23, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_23, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_5839 : Nat.Prime 5839 :=
  lucasRow (root := 6) (factors := [(2, 1), (3, 1), (7, 1), (139, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_139, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_47 : Nat.Prime 47 :=
  lucasRow (root := 5) (factors := [(2, 1), (23, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_23, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_73 : Nat.Prime 73 :=
  lucasRow (root := 5) (factors := [(2, 3), (3, 2)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_6863 : Nat.Prime 6863 :=
  lucasRow (root := 5) (factors := [(2, 1), (47, 1), (73, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_47, List.forall_mem_cons.mpr ⟨prime_73, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_8009 : Nat.Prime 8009 :=
  lucasRow (root := 3) (factors := [(2, 3), (7, 1), (11, 1), (13, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_193 : Nat.Prime 193 :=
  lucasRow (root := 5) (factors := [(2, 6), (3, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_773 : Nat.Prime 773 :=
  lucasRow (root := 2) (factors := [(2, 2), (193, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_193, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_9277 : Nat.Prime 9277 :=
  lucasRow (root := 5) (factors := [(2, 2), (3, 1), (773, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_773, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_71 : Nat.Prime 71 :=
  lucasRow (root := 7) (factors := [(2, 1), (5, 1), (7, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_10651 : Nat.Prime 10651 :=
  lucasRow (root := 7) (factors := [(2, 1), (3, 1), (5, 2), (71, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_71, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_3049 : Nat.Prime 3049 :=
  lucasRow (root := 11) (factors := [(2, 3), (3, 1), (127, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_127, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_12197 : Nat.Prime 12197 :=
  lucasRow (root := 2) (factors := [(2, 2), (3049, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3049, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_3457 : Nat.Prime 3457 :=
  lucasRow (root := 7) (factors := [(2, 7), (3, 3)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_13829 : Nat.Prime 13829 :=
  lucasRow (root := 2) (factors := [(2, 2), (3457, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3457, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_3907 : Nat.Prime 3907 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 2), (7, 1), (31, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_31, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_15629 : Nat.Prime 15629 :=
  lucasRow (root := 2) (factors := [(2, 2), (3907, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3907, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_17579 : Nat.Prime 17579 :=
  lucasRow (root := 2) (factors := [(2, 1), (11, 1), (17, 1), (47, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_cons.mpr ⟨prime_47, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_19687 : Nat.Prime 19687 :=
  lucasRow (root := 5) (factors := [(2, 1), (3, 1), (17, 1), (193, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_cons.mpr ⟨prime_193, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_21961 : Nat.Prime 21961 :=
  lucasRow (root := 17) (factors := [(2, 3), (3, 2), (5, 1), (61, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_61, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_271 : Nat.Prime 271 :=
  lucasRow (root := 6) (factors := [(2, 1), (3, 3), (5, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_24391 : Nat.Prime 24391 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 2), (5, 1), (271, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_271, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_27011 : Nat.Prime 27011 :=
  lucasRow (root := 2) (factors := [(2, 1), (5, 1), (37, 1), (73, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_37, List.forall_mem_cons.mpr ⟨prime_73, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_191 : Nat.Prime 191 :=
  lucasRow (root := 19) (factors := [(2, 1), (5, 1), (19, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_4967 : Nat.Prime 4967 :=
  lucasRow (root := 5) (factors := [(2, 1), (13, 1), (191, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_191, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_29803 : Nat.Prime 29803 :=
  lucasRow (root := 7) (factors := [(2, 1), (3, 1), (4967, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_4967, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_113 : Nat.Prime 113 :=
  lucasRow (root := 3) (factors := [(2, 4), (7, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_32771 : Nat.Prime 32771 :=
  lucasRow (root := 2) (factors := [(2, 1), (5, 1), (29, 1), (113, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_29, List.forall_mem_cons.mpr ⟨prime_113, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_89 : Nat.Prime 89 :=
  lucasRow (root := 3) (factors := [(2, 3), (11, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_179 : Nat.Prime 179 :=
  lucasRow (root := 2) (factors := [(2, 1), (89, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_89, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_359 : Nat.Prime 359 :=
  lucasRow (root := 7) (factors := [(2, 1), (179, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_179, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_719 : Nat.Prime 719 :=
  lucasRow (root := 11) (factors := [(2, 1), (359, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_359, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_35951 : Nat.Prime 35951 :=
  lucasRow (root := 11) (factors := [(2, 1), (5, 2), (719, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_719, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_39313 : Nat.Prime 39313 :=
  lucasRow (root := 10) (factors := [(2, 4), (3, 3), (7, 1), (13, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_241 : Nat.Prime 241 :=
  lucasRow (root := 7) (factors := [(2, 4), (3, 1), (5, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_42899 : Nat.Prime 42899 :=
  lucasRow (root := 2) (factors := [(2, 1), (89, 1), (241, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_89, List.forall_mem_cons.mpr ⟨prime_241, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_101 : Nat.Prime 101 :=
  lucasRow (root := 2) (factors := [(2, 2), (5, 2)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_46663 : Nat.Prime 46663 :=
  lucasRow (root := 5) (factors := [(2, 1), (3, 1), (7, 1), (11, 1), (101, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_101, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_281 : Nat.Prime 281 :=
  lucasRow (root := 3) (factors := [(2, 3), (5, 1), (7, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_563 : Nat.Prime 563 :=
  lucasRow (root := 2) (factors := [(2, 1), (281, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_281, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_50671 : Nat.Prime 50671 :=
  lucasRow (root := 11) (factors := [(2, 1), (3, 2), (5, 1), (563, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_563, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_269 : Nat.Prime 269 :=
  lucasRow (root := 2) (factors := [(2, 2), (67, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_67, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_54877 : Nat.Prime 54877 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 1), (17, 1), (269, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_cons.mpr ⟨prime_269, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_163 : Nat.Prime 163 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 4)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_59333 : Nat.Prime 59333 :=
  lucasRow (root := 2) (factors := [(2, 2), (7, 1), (13, 1), (163, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_163, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_16001 : Nat.Prime 16001 :=
  lucasRow (root := 3) (factors := [(2, 7), (5, 3)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_32003 : Nat.Prime 32003 :=
  lucasRow (root := 2) (factors := [(2, 1), (16001, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_16001, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_64007 : Nat.Prime 64007 :=
  lucasRow (root := 5) (factors := [(2, 1), (32003, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_32003, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_68927 : Nat.Prime 68927 :=
  lucasRow (root := 5) (factors := [(2, 1), (11, 1), (13, 1), (241, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_241, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_18523 : Nat.Prime 18523 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 3), (7, 3)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_74093 : Nat.Prime 74093 :=
  lucasRow (root := 2) (factors := [(2, 2), (18523, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_18523, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_79531 : Nat.Prime 79531 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 1), (5, 1), (11, 1), (241, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_241, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_463 : Nat.Prime 463 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (7, 1), (11, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_85193 : Nat.Prime 85193 :=
  lucasRow (root := 3) (factors := [(2, 3), (23, 1), (463, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_23, List.forall_mem_cons.mpr ⟨prime_463, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_283 : Nat.Prime 283 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (47, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_47, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_91127 : Nat.Prime 91127 :=
  lucasRow (root := 5) (factors := [(2, 1), (7, 1), (23, 1), (283, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_23, List.forall_mem_cons.mpr ⟨prime_283, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_547 : Nat.Prime 547 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 1), (7, 1), (13, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_97367 : Nat.Prime 97367 :=
  lucasRow (root := 5) (factors := [(2, 1), (89, 1), (547, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_89, List.forall_mem_cons.mpr ⟨prime_547, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_509 : Nat.Prime 509 :=
  lucasRow (root := 2) (factors := [(2, 2), (127, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_127, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_103837 : Nat.Prime 103837 :=
  lucasRow (root := 5) (factors := [(2, 2), (3, 1), (17, 1), (509, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_cons.mpr ⟨prime_509, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_53 : Nat.Prime 53 :=
  lucasRow (root := 2) (factors := [(2, 2), (13, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_107 : Nat.Prime 107 :=
  lucasRow (root := 2) (factors := [(2, 1), (53, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_53, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_643 : Nat.Prime 643 :=
  lucasRow (root := 11) (factors := [(2, 1), (3, 1), (107, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_107, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_110597 : Nat.Prime 110597 :=
  lucasRow (root := 2) (factors := [(2, 2), (43, 1), (643, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_43, List.forall_mem_cons.mpr ⟨prime_643, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_661 : Nat.Prime 661 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 1), (5, 1), (11, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_117659 : Nat.Prime 117659 :=
  lucasRow (root := 2) (factors := [(2, 1), (89, 1), (661, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_89, List.forall_mem_cons.mpr ⟨prime_661, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_62501 : Nat.Prime 62501 :=
  lucasRow (root := 2) (factors := [(2, 2), (5, 6)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_125003 : Nat.Prime 125003 :=
  lucasRow (root := 2) (factors := [(2, 1), (62501, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_62501, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_132661 : Nat.Prime 132661 :=
  lucasRow (root := 6) (factors := [(2, 2), (3, 2), (5, 1), (11, 1), (67, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_67, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_109 : Nat.Prime 109 :=
  lucasRow (root := 6) (factors := [(2, 2), (3, 3)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_140611 : Nat.Prime 140611 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 1), (5, 1), (43, 1), (109, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_43, List.forall_mem_cons.mpr ⟨prime_109, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_59 : Nat.Prime 59 :=
  lucasRow (root := 2) (factors := [(2, 1), (29, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_29, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_709 : Nat.Prime 709 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 1), (59, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_59, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_148891 : Nat.Prime 148891 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 1), (5, 1), (7, 1), (709, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_709, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_149 : Nat.Prime 149 :=
  lucasRow (root := 2) (factors := [(2, 2), (37, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_37, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_1193 : Nat.Prime 1193 :=
  lucasRow (root := 3) (factors := [(2, 3), (149, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_149, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_157477 : Nat.Prime 157477 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 1), (11, 1), (1193, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_1193, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_2311 : Nat.Prime 2311 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (5, 1), (7, 1), (11, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_166393 : Nat.Prime 166393 :=
  lucasRow (root := 5) (factors := [(2, 3), (3, 2), (2311, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_2311, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_2927 : Nat.Prime 2927 :=
  lucasRow (root := 5) (factors := [(2, 1), (7, 1), (11, 1), (19, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_175621 : Nat.Prime 175621 :=
  lucasRow (root := 11) (factors := [(2, 2), (3, 1), (5, 1), (2927, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_2927, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_185221 : Nat.Prime 185221 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 3), (5, 1), (7, 3)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_195121 : Nat.Prime 195121 :=
  lucasRow (root := 17) (factors := [(2, 4), (3, 2), (5, 1), (271, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_271, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_205391 : Nat.Prime 205391 :=
  lucasRow (root := 7) (factors := [(2, 1), (5, 1), (19, 1), (23, 1), (47, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_cons.mpr ⟨prime_23, List.forall_mem_cons.mpr ⟨prime_47, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_257 : Nat.Prime 257 :=
  lucasRow (root := 3) (factors := [(2, 8)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_nil _⟩) (by decide +kernel)

private theorem prime_1543 : Nat.Prime 1543 :=
  lucasRow (root := 5) (factors := [(2, 1), (3, 1), (257, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_257, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_108011 : Nat.Prime 108011 :=
  lucasRow (root := 7) (factors := [(2, 1), (5, 1), (7, 1), (1543, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_1543, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_216023 : Nat.Prime 216023 :=
  lucasRow (root := 5) (factors := [(2, 1), (108011, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_108011, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_97 : Nat.Prime 97 :=
  lucasRow (root := 5) (factors := [(2, 5), (3, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_22699 : Nat.Prime 22699 :=
  lucasRow (root := 12) (factors := [(2, 1), (3, 2), (13, 1), (97, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_97, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_226991 : Nat.Prime 226991 :=
  lucasRow (root := 7) (factors := [(2, 1), (5, 1), (22699, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_22699, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_331 : Nat.Prime 331 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (5, 1), (11, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_23833 : Nat.Prime 23833 :=
  lucasRow (root := 5) (factors := [(2, 3), (3, 2), (331, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_331, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_238331 : Nat.Prime 238331 :=
  lucasRow (root := 6) (factors := [(2, 1), (5, 1), (23833, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_23833, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_250049 : Nat.Prime 250049 :=
  lucasRow (root := 3) (factors := [(2, 6), (3907, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3907, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_43691 : Nat.Prime 43691 :=
  lucasRow (root := 6) (factors := [(2, 1), (5, 1), (17, 1), (257, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_cons.mpr ⟨prime_257, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_262147 : Nat.Prime 262147 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 1), (43691, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_43691, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_274627 : Nat.Prime 274627 :=
  lucasRow (root := 13) (factors := [(2, 1), (3, 2), (11, 1), (19, 1), (73, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_cons.mpr ⟨prime_73, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_287501 : Nat.Prime 287501 :=
  lucasRow (root := 2) (factors := [(2, 2), (5, 5), (23, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_23, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_1489 : Nat.Prime 1489 :=
  lucasRow (root := 14) (factors := [(2, 4), (3, 1), (31, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_31, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_300779 : Nat.Prime 300779 :=
  lucasRow (root := 2) (factors := [(2, 1), (101, 1), (1489, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_101, List.forall_mem_cons.mpr ⟨prime_1489, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_1123 : Nat.Prime 1123 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 1), (11, 1), (17, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_314441 : Nat.Prime 314441 :=
  lucasRow (root := 6) (factors := [(2, 3), (5, 1), (7, 1), (1123, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_1123, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_328511 : Nat.Prime 328511 :=
  lucasRow (root := 17) (factors := [(2, 1), (5, 1), (7, 1), (13, 1), (19, 2)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_79 : Nat.Prime 79 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (13, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_41 : Nat.Prime 41 :=
  lucasRow (root := 6) (factors := [(2, 3), (5, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_83 : Nat.Prime 83 :=
  lucasRow (root := 2) (factors := [(2, 1), (41, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_41, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_167 : Nat.Prime 167 :=
  lucasRow (root := 5) (factors := [(2, 1), (83, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_83, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_343019 : Nat.Prime 343019 :=
  lucasRow (root := 2) (factors := [(2, 1), (13, 1), (79, 1), (167, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_79, List.forall_mem_cons.mpr ⟨prime_167, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_1657 : Nat.Prime 1657 :=
  lucasRow (root := 11) (factors := [(2, 3), (3, 2), (23, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_23, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_357913 : Nat.Prime 357913 :=
  lucasRow (root := 11) (factors := [(2, 3), (3, 3), (1657, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_1657, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_103 : Nat.Prime 103 :=
  lucasRow (root := 5) (factors := [(2, 1), (3, 1), (17, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_151 : Nat.Prime 151 :=
  lucasRow (root := 6) (factors := [(2, 1), (3, 1), (5, 2)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_373273 : Nat.Prime 373273 :=
  lucasRow (root := 7) (factors := [(2, 3), (3, 1), (103, 1), (151, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_103, List.forall_mem_cons.mpr ⟨prime_151, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_1409 : Nat.Prime 1409 :=
  lucasRow (root := 3) (factors := [(2, 7), (11, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_2819 : Nat.Prime 2819 :=
  lucasRow (root := 2) (factors := [(2, 1), (1409, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_1409, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_389023 : Nat.Prime 389023 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (23, 1), (2819, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_23, List.forall_mem_cons.mpr ⟨prime_2819, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_202613 : Nat.Prime 202613 :=
  lucasRow (root := 2) (factors := [(2, 2), (37, 3)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_37, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_405227 : Nat.Prime 405227 :=
  lucasRow (root := 2) (factors := [(2, 1), (202613, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_202613, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_421891 : Nat.Prime 421891 :=
  lucasRow (root := 7) (factors := [(2, 1), (3, 1), (5, 1), (7, 3), (41, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_41, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_3181 : Nat.Prime 3181 :=
  lucasRow (root := 7) (factors := [(2, 2), (3, 1), (5, 1), (53, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_53, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_438979 : Nat.Prime 438979 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 1), (23, 1), (3181, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_23, List.forall_mem_cons.mpr ⟨prime_3181, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_131 : Nat.Prime 131 :=
  lucasRow (root := 2) (factors := [(2, 1), (5, 1), (13, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_3407 : Nat.Prime 3407 :=
  lucasRow (root := 5) (factors := [(2, 1), (13, 1), (131, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_131, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_456539 : Nat.Prime 456539 :=
  lucasRow (root := 2) (factors := [(2, 1), (67, 1), (3407, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_67, List.forall_mem_cons.mpr ⟨prime_3407, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_409 : Nat.Prime 409 :=
  lucasRow (root := 21) (factors := [(2, 3), (3, 1), (17, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_4091 : Nat.Prime 4091 :=
  lucasRow (root := 2) (factors := [(2, 1), (5, 1), (409, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_409, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_474557 : Nat.Prime 474557 :=
  lucasRow (root := 2) (factors := [(2, 2), (29, 1), (4091, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_29, List.forall_mem_cons.mpr ⟨prime_4091, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_493043 : Nat.Prime 493043 :=
  lucasRow (root := 2) (factors := [(2, 1), (11, 1), (73, 1), (307, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_73, List.forall_mem_cons.mpr ⟨prime_307, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_512009 : Nat.Prime 512009 :=
  lucasRow (root := 3) (factors := [(2, 3), (7, 1), (41, 1), (223, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_41, List.forall_mem_cons.mpr ⟨prime_223, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_531457 : Nat.Prime 531457 :=
  lucasRow (root := 5) (factors := [(2, 10), (3, 1), (173, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_173, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_1451 : Nat.Prime 1451 :=
  lucasRow (root := 2) (factors := [(2, 1), (5, 2), (29, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_29, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_551381 : Nat.Prime 551381 :=
  lucasRow (root := 3) (factors := [(2, 2), (5, 1), (19, 1), (1451, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_cons.mpr ⟨prime_1451, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_2269 : Nat.Prime 2269 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 4), (7, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_571789 : Nat.Prime 571789 :=
  lucasRow (root := 6) (factors := [(2, 2), (3, 2), (7, 1), (2269, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_2269, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_592723 : Nat.Prime 592723 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 2), (13, 1), (17, 1), (149, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_cons.mpr ⟨prime_149, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_293 : Nat.Prime 293 :=
  lucasRow (root := 2) (factors := [(2, 2), (73, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_73, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_614129 : Nat.Prime 614129 :=
  lucasRow (root := 3) (factors := [(2, 4), (131, 1), (293, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_131, List.forall_mem_cons.mpr ⟨prime_293, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_10259 : Nat.Prime 10259 :=
  lucasRow (root := 2) (factors := [(2, 1), (23, 1), (223, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_23, List.forall_mem_cons.mpr ⟨prime_223, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_636059 : Nat.Prime 636059 :=
  lucasRow (root := 2) (factors := [(2, 1), (31, 1), (10259, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_31, List.forall_mem_cons.mpr ⟨prime_10259, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_439 : Nat.Prime 439 :=
  lucasRow (root := 15) (factors := [(2, 1), (3, 1), (73, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_73, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_109751 : Nat.Prime 109751 :=
  lucasRow (root := 11) (factors := [(2, 1), (5, 3), (439, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_439, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_658507 : Nat.Prime 658507 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (109751, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_109751, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_631 : Nat.Prime 631 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 2), (5, 1), (7, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_681481 : Nat.Prime 681481 :=
  lucasRow (root := 7) (factors := [(2, 3), (3, 3), (5, 1), (631, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_631, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_117497 : Nat.Prime 117497 :=
  lucasRow (root := 3) (factors := [(2, 3), (19, 1), (773, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_cons.mpr ⟨prime_773, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_704983 : Nat.Prime 704983 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (117497, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_117497, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_401 : Nat.Prime 401 :=
  lucasRow (root := 3) (factors := [(2, 4), (5, 2)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_729019 : Nat.Prime 729019 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 2), (101, 1), (401, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_101, List.forall_mem_cons.mpr ⟨prime_401, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_1847 : Nat.Prime 1847 :=
  lucasRow (root := 5) (factors := [(2, 1), (13, 1), (71, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_71, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_125597 : Nat.Prime 125597 :=
  lucasRow (root := 3) (factors := [(2, 2), (17, 1), (1847, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_cons.mpr ⟨prime_1847, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_753583 : Nat.Prime 753583 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (125597, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_125597, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_64891 : Nat.Prime 64891 :=
  lucasRow (root := 10) (factors := [(2, 1), (3, 2), (5, 1), (7, 1), (103, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_103, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_778693 : Nat.Prime 778693 :=
  lucasRow (root := 6) (factors := [(2, 2), (3, 1), (64891, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_64891, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_1117 : Nat.Prime 1117 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 2), (31, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_31, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_11171 : Nat.Prime 11171 :=
  lucasRow (root := 2) (factors := [(2, 1), (5, 1), (1117, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_1117, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_22343 : Nat.Prime 22343 :=
  lucasRow (root := 5) (factors := [(2, 1), (11171, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_11171, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_44687 : Nat.Prime 44687 :=
  lucasRow (root := 5) (factors := [(2, 1), (22343, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_22343, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_804367 : Nat.Prime 804367 :=
  lucasRow (root := 5) (factors := [(2, 1), (3, 2), (44687, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_44687, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_239 : Nat.Prime 239 :=
  lucasRow (root := 7) (factors := [(2, 1), (7, 1), (17, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_479 : Nat.Prime 479 :=
  lucasRow (root := 13) (factors := [(2, 1), (239, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_239, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_830587 : Nat.Prime 830587 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 1), (17, 2), (479, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_cons.mpr ⟨prime_479, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_1181 : Nat.Prime 1181 :=
  lucasRow (root := 7) (factors := [(2, 2), (5, 1), (59, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_59, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_857407 : Nat.Prime 857407 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (11, 2), (1181, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_1181, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_147457 : Nat.Prime 147457 :=
  lucasRow (root := 10) (factors := [(2, 14), (3, 2)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_884743 : Nat.Prime 884743 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (147457, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_147457, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_313 : Nat.Prime 313 :=
  lucasRow (root := 10) (factors := [(2, 3), (3, 1), (13, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_50707 : Nat.Prime 50707 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 4), (313, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_313, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_912727 : Nat.Prime 912727 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 2), (50707, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_50707, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_181 : Nat.Prime 181 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 2), (5, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_941201 : Nat.Prime 941201 :=
  lucasRow (root := 3) (factors := [(2, 4), (5, 2), (13, 1), (181, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_181, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_40429 : Nat.Prime 40429 :=
  lucasRow (root := 14) (factors := [(2, 2), (3, 2), (1123, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_1123, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_161717 : Nat.Prime 161717 :=
  lucasRow (root := 2) (factors := [(2, 2), (40429, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_40429, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_970303 : Nat.Prime 970303 :=
  lucasRow (root := 17) (factors := [(2, 1), (3, 1), (161717, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_161717, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_499 : Nat.Prime 499 :=
  lucasRow (root := 7) (factors := [(2, 1), (3, 1), (83, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_83, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_166667 : Nat.Prime 166667 :=
  lucasRow (root := 2) (factors := [(2, 1), (167, 1), (499, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_167, List.forall_mem_cons.mpr ⟨prime_499, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_1000003 : Nat.Prime 1000003 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 1), (166667, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_166667, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_515153 : Nat.Prime 515153 :=
  lucasRow (root := 3) (factors := [(2, 4), (11, 1), (2927, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_2927, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_1030307 : Nat.Prime 1030307 :=
  lucasRow (root := 2) (factors := [(2, 1), (515153, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_515153, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_1061227 : Nat.Prime 1061227 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 2), (19, 1), (29, 1), (107, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_cons.mpr ⟨prime_29, List.forall_mem_cons.mpr ⟨prime_107, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_4751 : Nat.Prime 4751 :=
  lucasRow (root := 19) (factors := [(2, 1), (5, 3), (19, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_1092731 : Nat.Prime 1092731 :=
  lucasRow (root := 2) (factors := [(2, 1), (5, 1), (23, 1), (4751, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_23, List.forall_mem_cons.mpr ⟨prime_4751, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_18143 : Nat.Prime 18143 :=
  lucasRow (root := 5) (factors := [(2, 1), (47, 1), (193, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_47, List.forall_mem_cons.mpr ⟨prime_193, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_1124867 : Nat.Prime 1124867 :=
  lucasRow (root := 5) (factors := [(2, 1), (31, 1), (18143, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_31, List.forall_mem_cons.mpr ⟨prime_18143, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_1157627 : Nat.Prime 1157627 :=
  lucasRow (root := 2) (factors := [(2, 1), (53, 1), (67, 1), (163, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_53, List.forall_mem_cons.mpr ⟨prime_67, List.forall_mem_cons.mpr ⟨prime_163, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_397 : Nat.Prime 397 :=
  lucasRow (root := 5) (factors := [(2, 2), (3, 2), (11, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_99251 : Nat.Prime 99251 :=
  lucasRow (root := 10) (factors := [(2, 1), (5, 3), (397, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_397, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_198503 : Nat.Prime 198503 :=
  lucasRow (root := 5) (factors := [(2, 1), (99251, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_99251, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_1191019 : Nat.Prime 1191019 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 1), (198503, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_198503, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_15313 : Nat.Prime 15313 :=
  lucasRow (root := 5) (factors := [(2, 4), (3, 1), (11, 1), (29, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_29, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_61253 : Nat.Prime 61253 :=
  lucasRow (root := 2) (factors := [(2, 2), (15313, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_15313, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_1225061 : Nat.Prime 1225061 :=
  lucasRow (root := 7) (factors := [(2, 2), (5, 1), (61253, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_61253, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_52489 : Nat.Prime 52489 :=
  lucasRow (root := 7) (factors := [(2, 3), (3, 8)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_1259737 : Nat.Prime 1259737 :=
  lucasRow (root := 7) (factors := [(2, 3), (3, 1), (52489, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_52489, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_2791 : Nat.Prime 2791 :=
  lucasRow (root := 6) (factors := [(2, 1), (3, 2), (5, 1), (31, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_31, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_161879 : Nat.Prime 161879 :=
  lucasRow (root := 7) (factors := [(2, 1), (29, 1), (2791, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_29, List.forall_mem_cons.mpr ⟨prime_2791, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_1295033 : Nat.Prime 1295033 :=
  lucasRow (root := 3) (factors := [(2, 3), (161879, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_161879, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_1331023 : Nat.Prime 1331023 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (7, 1), (11, 1), (43, 1), (67, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_43, List.forall_mem_cons.mpr ⟨prime_67, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_32563 : Nat.Prime 32563 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 5), (67, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_67, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_1367647 : Nat.Prime 1367647 :=
  lucasRow (root := 5) (factors := [(2, 1), (3, 1), (7, 1), (32563, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_32563, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_1404937 : Nat.Prime 1404937 :=
  lucasRow (root := 5) (factors := [(2, 3), (3, 2), (13, 1), (19, 1), (79, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_cons.mpr ⟨prime_79, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_4219 : Nat.Prime 4219 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 1), (19, 1), (37, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_cons.mpr ⟨prime_37, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_1442899 : Nat.Prime 1442899 :=
  lucasRow (root := 10) (factors := [(2, 1), (3, 2), (19, 1), (4219, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_cons.mpr ⟨prime_4219, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_1481551 : Nat.Prime 1481551 :=
  lucasRow (root := 13) (factors := [(2, 1), (3, 1), (5, 2), (7, 1), (17, 1), (83, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_cons.mpr ⟨prime_83, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_619 : Nat.Prime 619 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 1), (103, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_103, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_2477 : Nat.Prime 2477 :=
  lucasRow (root := 2) (factors := [(2, 2), (619, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_619, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_1520879 : Nat.Prime 1520879 :=
  lucasRow (root := 19) (factors := [(2, 1), (307, 1), (2477, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_307, List.forall_mem_cons.mpr ⟨prime_2477, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_1560901 : Nat.Prime 1560901 :=
  lucasRow (root := 7) (factors := [(2, 2), (3, 1), (5, 2), (11, 2), (43, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_43, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_1601617 : Nat.Prime 1601617 :=
  lucasRow (root := 5) (factors := [(2, 4), (3, 1), (61, 1), (547, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_61, List.forall_mem_cons.mpr ⟨prime_547, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_410759 : Nat.Prime 410759 :=
  lucasRow (root := 13) (factors := [(2, 1), (59, 3)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_59, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_821519 : Nat.Prime 821519 :=
  lucasRow (root := 17) (factors := [(2, 1), (410759, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_410759, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_1643039 : Nat.Prime 1643039 :=
  lucasRow (root := 13) (factors := [(2, 1), (821519, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_821519, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_653 : Nat.Prime 653 :=
  lucasRow (root := 2) (factors := [(2, 2), (163, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_163, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_3919 : Nat.Prime 3919 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (653, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_653, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_1685171 : Nat.Prime 1685171 :=
  lucasRow (root := 2) (factors := [(2, 1), (5, 1), (43, 1), (3919, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_43, List.forall_mem_cons.mpr ⟨prime_3919, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_6353 : Nat.Prime 6353 :=
  lucasRow (root := 3) (factors := [(2, 4), (397, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_397, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_1728017 : Nat.Prime 1728017 :=
  lucasRow (root := 3) (factors := [(2, 4), (17, 1), (6353, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_cons.mpr ⟨prime_6353, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_26053 : Nat.Prime 26053 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 1), (13, 1), (167, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_167, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_885803 : Nat.Prime 885803 :=
  lucasRow (root := 2) (factors := [(2, 1), (17, 1), (26053, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_cons.mpr ⟨prime_26053, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_1771607 : Nat.Prime 1771607 :=
  lucasRow (root := 5) (factors := [(2, 1), (885803, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_885803, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_1019 : Nat.Prime 1019 :=
  lucasRow (root := 2) (factors := [(2, 1), (509, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_509, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_1815859 : Nat.Prime 1815859 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 4), (11, 1), (1019, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_1019, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_349 : Nat.Prime 349 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 1), (29, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_29, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_1860869 : Nat.Prime 1860869 :=
  lucasRow (root := 2) (factors := [(2, 2), (31, 1), (43, 1), (349, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_31, List.forall_mem_cons.mpr ⟨prime_43, List.forall_mem_cons.mpr ⟨prime_349, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_739 : Nat.Prime 739 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 2), (41, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_41, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_317771 : Nat.Prime 317771 :=
  lucasRow (root := 2) (factors := [(2, 1), (5, 1), (43, 1), (739, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_43, List.forall_mem_cons.mpr ⟨prime_739, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_1906627 : Nat.Prime 1906627 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 1), (317771, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_317771, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_449 : Nat.Prime 449 :=
  lucasRow (root := 3) (factors := [(2, 6), (7, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_1953151 : Nat.Prime 1953151 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (5, 2), (29, 1), (449, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_29, List.forall_mem_cons.mpr ⟨prime_449, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_1163 : Nat.Prime 1163 :=
  lucasRow (root := 5) (factors := [(2, 1), (7, 1), (83, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_83, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_100019 : Nat.Prime 100019 :=
  lucasRow (root := 2) (factors := [(2, 1), (43, 1), (1163, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_43, List.forall_mem_cons.mpr ⟨prime_1163, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_2000381 : Nat.Prime 2000381 :=
  lucasRow (root := 3) (factors := [(2, 2), (5, 1), (100019, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_100019, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_569 : Nat.Prime 569 :=
  lucasRow (root := 3) (factors := [(2, 3), (71, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_71, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_170701 : Nat.Prime 170701 :=
  lucasRow (root := 6) (factors := [(2, 2), (3, 1), (5, 2), (569, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_569, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_2048413 : Nat.Prime 2048413 :=
  lucasRow (root := 5) (factors := [(2, 2), (3, 1), (170701, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_170701, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_2097169 : Nat.Prime 2097169 :=
  lucasRow (root := 47) (factors := [(2, 4), (3, 1), (43691, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_43691, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_337 : Nat.Prime 337 :=
  lucasRow (root := 10) (factors := [(2, 4), (3, 1), (7, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_2146691 : Nat.Prime 2146691 :=
  lucasRow (root := 6) (factors := [(2, 1), (5, 1), (7, 2), (13, 1), (337, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_337, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_523 : Nat.Prime 523 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 2), (29, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_29, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_5231 : Nat.Prime 5231 :=
  lucasRow (root := 7) (factors := [(2, 1), (5, 1), (523, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_523, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_2197021 : Nat.Prime 2197021 :=
  lucasRow (root := 6) (factors := [(2, 2), (3, 1), (5, 1), (7, 1), (5231, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_5231, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_14411 : Nat.Prime 14411 :=
  lucasRow (root := 2) (factors := [(2, 1), (5, 1), (11, 1), (131, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_131, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_2248117 : Nat.Prime 2248117 :=
  lucasRow (root := 5) (factors := [(2, 2), (3, 1), (13, 1), (14411, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_14411, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_10177 : Nat.Prime 10177 :=
  lucasRow (root := 7) (factors := [(2, 6), (3, 1), (53, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_53, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_2300003 : Nat.Prime 2300003 :=
  lucasRow (root := 2) (factors := [(2, 1), (113, 1), (10177, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_113, List.forall_mem_cons.mpr ⟨prime_10177, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_919 : Nat.Prime 919 :=
  lucasRow (root := 7) (factors := [(2, 1), (3, 3), (17, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_2352641 : Nat.Prime 2352641 :=
  lucasRow (root := 3) (factors := [(2, 9), (5, 1), (919, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_919, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_20051 : Nat.Prime 20051 :=
  lucasRow (root := 2) (factors := [(2, 1), (5, 2), (401, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_401, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_2406121 : Nat.Prime 2406121 :=
  lucasRow (root := 23) (factors := [(2, 3), (3, 1), (5, 1), (20051, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_20051, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_4271 : Nat.Prime 4271 :=
  lucasRow (root := 7) (factors := [(2, 1), (5, 1), (7, 1), (61, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_61, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_8543 : Nat.Prime 8543 :=
  lucasRow (root := 5) (factors := [(2, 1), (4271, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_4271, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_205033 : Nat.Prime 205033 :=
  lucasRow (root := 10) (factors := [(2, 3), (3, 1), (8543, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_8543, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_2460397 : Nat.Prime 2460397 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 1), (205033, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_205033, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_209623 : Nat.Prime 209623 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (7, 2), (23, 1), (31, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_23, List.forall_mem_cons.mpr ⟨prime_31, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_2515477 : Nat.Prime 2515477 :=
  lucasRow (root := 5) (factors := [(2, 2), (3, 1), (209623, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_209623, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_2551 : Nat.Prime 2551 :=
  lucasRow (root := 6) (factors := [(2, 1), (3, 1), (5, 2), (17, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_2571409 : Nat.Prime 2571409 :=
  lucasRow (root := 29) (factors := [(2, 4), (3, 2), (7, 1), (2551, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_2551, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_311 : Nat.Prime 311 :=
  lucasRow (root := 17) (factors := [(2, 1), (5, 1), (31, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_31, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_3733 : Nat.Prime 3733 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 1), (311, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_311, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_59729 : Nat.Prime 59729 :=
  lucasRow (root := 3) (factors := [(2, 4), (3733, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3733, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_2628077 : Nat.Prime 2628077 :=
  lucasRow (root := 2) (factors := [(2, 2), (11, 1), (59729, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_59729, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_911 : Nat.Prime 911 :=
  lucasRow (root := 17) (factors := [(2, 1), (5, 1), (7, 1), (13, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_2685629 : Nat.Prime 2685629 :=
  lucasRow (root := 2) (factors := [(2, 2), (11, 1), (67, 1), (911, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_67, List.forall_mem_cons.mpr ⟨prime_911, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_31907 : Nat.Prime 31907 :=
  lucasRow (root := 2) (factors := [(2, 1), (7, 1), (43, 1), (53, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_43, List.forall_mem_cons.mpr ⟨prime_53, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_2744003 : Nat.Prime 2744003 :=
  lucasRow (root := 2) (factors := [(2, 1), (43, 1), (31907, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_43, List.forall_mem_cons.mpr ⟨prime_31907, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_4273 : Nat.Prime 4273 :=
  lucasRow (root := 5) (factors := [(2, 4), (3, 1), (89, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_89, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_17093 : Nat.Prime 17093 :=
  lucasRow (root := 2) (factors := [(2, 2), (4273, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_4273, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_2803253 : Nat.Prime 2803253 :=
  lucasRow (root := 2) (factors := [(2, 2), (41, 1), (17093, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_41, List.forall_mem_cons.mpr ⟨prime_17093, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_15907 : Nat.Prime 15907 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 1), (11, 1), (241, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_241, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_95443 : Nat.Prime 95443 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (15907, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_15907, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_2863291 : Nat.Prime 2863291 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 1), (5, 1), (95443, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_95443, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_967 : Nat.Prime 967 :=
  lucasRow (root := 5) (factors := [(2, 1), (3, 1), (7, 1), (23, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_23, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_2924209 : Nat.Prime 2924209 :=
  lucasRow (root := 17) (factors := [(2, 4), (3, 3), (7, 1), (967, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_967, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_2985991 : Nat.Prime 2985991 :=
  lucasRow (root := 13) (factors := [(2, 1), (3, 1), (5, 1), (7, 1), (59, 1), (241, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_59, List.forall_mem_cons.mpr ⟨prime_241, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_3048629 : Nat.Prime 3048629 :=
  lucasRow (root := 3) (factors := [(2, 2), (11, 1), (193, 1), (359, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_193, List.forall_mem_cons.mpr ⟨prime_359, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_2161 : Nat.Prime 2161 :=
  lucasRow (root := 23) (factors := [(2, 4), (3, 3), (5, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_12967 : Nat.Prime 12967 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (2161, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_2161, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_51869 : Nat.Prime 51869 :=
  lucasRow (root := 2) (factors := [(2, 2), (12967, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_12967, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_3112141 : Nat.Prime 3112141 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 1), (5, 1), (51869, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_51869, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_88237 : Nat.Prime 88237 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 3), (19, 1), (43, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_cons.mpr ⟨prime_43, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_3176533 : Nat.Prime 3176533 :=
  lucasRow (root := 6) (factors := [(2, 2), (3, 2), (88237, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_88237, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_1801 : Nat.Prime 1801 :=
  lucasRow (root := 11) (factors := [(2, 3), (3, 2), (5, 2)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_3241801 : Nat.Prime 3241801 :=
  lucasRow (root := 7) (factors := [(2, 3), (3, 2), (5, 2), (1801, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_1801, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_7129 : Nat.Prime 7129 :=
  lucasRow (root := 7) (factors := [(2, 3), (3, 4), (11, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_28517 : Nat.Prime 28517 :=
  lucasRow (root := 2) (factors := [(2, 2), (7129, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7129, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_3307973 : Nat.Prime 3307973 :=
  lucasRow (root := 2) (factors := [(2, 2), (29, 1), (28517, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_29, List.forall_mem_cons.mpr ⟨prime_28517, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_562501 : Nat.Prime 562501 :=
  lucasRow (root := 14) (factors := [(2, 2), (3, 2), (5, 6)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_3375007 : Nat.Prime 3375007 :=
  lucasRow (root := 17) (factors := [(2, 1), (3, 1), (562501, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_562501, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_3442963 : Nat.Prime 3442963 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 1), (23, 1), (61, 1), (409, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_23, List.forall_mem_cons.mpr ⟨prime_61, List.forall_mem_cons.mpr ⟨prime_409, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_5701 : Nat.Prime 5701 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 1), (5, 2), (19, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_3511817 : Nat.Prime 3511817 :=
  lucasRow (root := 3) (factors := [(2, 3), (7, 1), (11, 1), (5701, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_5701, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_1789 : Nat.Prime 1789 :=
  lucasRow (root := 6) (factors := [(2, 2), (3, 1), (149, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_149, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_3581579 : Nat.Prime 3581579 :=
  lucasRow (root := 6) (factors := [(2, 1), (7, 1), (11, 1), (13, 1), (1789, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_1789, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_4831 : Nat.Prime 4831 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (5, 1), (7, 1), (23, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_23, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_86959 : Nat.Prime 86959 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 2), (4831, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_4831, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_3652279 : Nat.Prime 3652279 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (7, 1), (86959, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_86959, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_11083 : Nat.Prime 11083 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 1), (1847, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_1847, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_930973 : Nat.Prime 930973 :=
  lucasRow (root := 6) (factors := [(2, 2), (3, 1), (7, 1), (11083, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_11083, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_3723893 : Nat.Prime 3723893 :=
  lucasRow (root := 2) (factors := [(2, 2), (930973, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_930973, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_10847 : Nat.Prime 10847 :=
  lucasRow (root := 5) (factors := [(2, 1), (11, 1), (17, 1), (29, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_cons.mpr ⟨prime_29, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_3796451 : Nat.Prime 3796451 :=
  lucasRow (root := 2) (factors := [(2, 1), (5, 2), (7, 1), (10847, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_10847, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_3869917 : Nat.Prime 3869917 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 1), (31, 1), (101, 1), (103, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_31, List.forall_mem_cons.mpr ⟨prime_101, List.forall_mem_cons.mpr ⟨prime_103, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_1103 : Nat.Prime 1103 :=
  lucasRow (root := 5) (factors := [(2, 1), (19, 1), (29, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_cons.mpr ⟨prime_29, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_3944329 : Nat.Prime 3944329 :=
  lucasRow (root := 29) (factors := [(2, 3), (3, 1), (149, 1), (1103, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_149, List.forall_mem_cons.mpr ⟨prime_1103, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_821 : Nat.Prime 821 :=
  lucasRow (root := 2) (factors := [(2, 2), (5, 1), (41, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_41, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_55829 : Nat.Prime 55829 :=
  lucasRow (root := 2) (factors := [(2, 2), (17, 1), (821, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_cons.mpr ⟨prime_821, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_4019689 : Nat.Prime 4019689 :=
  lucasRow (root := 17) (factors := [(2, 3), (3, 2), (55829, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_55829, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_907 : Nat.Prime 907 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 1), (151, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_151, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_1129 : Nat.Prime 1129 :=
  lucasRow (root := 11) (factors := [(2, 3), (3, 1), (47, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_47, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_4096013 : Nat.Prime 4096013 :=
  lucasRow (root := 2) (factors := [(2, 2), (907, 1), (1129, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_907, List.forall_mem_cons.mpr ⟨prime_1129, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_6173 : Nat.Prime 6173 :=
  lucasRow (root := 2) (factors := [(2, 2), (1543, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_1543, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_12347 : Nat.Prime 12347 :=
  lucasRow (root := 2) (factors := [(2, 1), (6173, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_6173, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_4173287 : Nat.Prime 4173287 :=
  lucasRow (root := 5) (factors := [(2, 1), (13, 2), (12347, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_12347, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_4251553 : Nat.Prime 4251553 :=
  lucasRow (root := 7) (factors := [(2, 5), (3, 1), (67, 1), (661, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_67, List.forall_mem_cons.mpr ⟨prime_661, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_17749 : Nat.Prime 17749 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 2), (17, 1), (29, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_cons.mpr ⟨prime_29, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_4330757 : Nat.Prime 4330757 :=
  lucasRow (root := 2) (factors := [(2, 2), (61, 1), (17749, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_61, List.forall_mem_cons.mpr ⟨prime_17749, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_31063 : Nat.Prime 31063 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (31, 1), (167, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_31, List.forall_mem_cons.mpr ⟨prime_167, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_4410947 : Nat.Prime 4410947 :=
  lucasRow (root := 2) (factors := [(2, 1), (71, 1), (31063, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_71, List.forall_mem_cons.mpr ⟨prime_31063, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_1699 : Nat.Prime 1699 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (283, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_283, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_4492157 : Nat.Prime 4492157 :=
  lucasRow (root := 2) (factors := [(2, 2), (661, 1), (1699, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_661, List.forall_mem_cons.mpr ⟨prime_1699, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_24593 : Nat.Prime 24593 :=
  lucasRow (root := 3) (factors := [(2, 4), (29, 1), (53, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_29, List.forall_mem_cons.mpr ⟨prime_53, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_4574299 : Nat.Prime 4574299 :=
  lucasRow (root := 17) (factors := [(2, 1), (3, 1), (31, 1), (24593, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_31, List.forall_mem_cons.mpr ⟨prime_24593, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_4657493 : Nat.Prime 4657493 :=
  lucasRow (root := 2) (factors := [(2, 2), (7, 1), (181, 1), (919, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_181, List.forall_mem_cons.mpr ⟨prime_919, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_691 : Nat.Prime 691 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (5, 1), (23, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_23, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_4741643 : Nat.Prime 4741643 :=
  lucasRow (root := 2) (factors := [(2, 1), (47, 1), (73, 1), (691, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_47, List.forall_mem_cons.mpr ⟨prime_73, List.forall_mem_cons.mpr ⟨prime_691, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_157 : Nat.Prime 157 :=
  lucasRow (root := 5) (factors := [(2, 2), (3, 1), (13, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_1206703 : Nat.Prime 1206703 :=
  lucasRow (root := 7) (factors := [(2, 1), (3, 2), (7, 1), (61, 1), (157, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_61, List.forall_mem_cons.mpr ⟨prime_157, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_4826813 : Nat.Prime 4826813 :=
  lucasRow (root := 2) (factors := [(2, 2), (1206703, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_1206703, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_4913009 : Nat.Prime 4913009 :=
  lucasRow (root := 3) (factors := [(2, 4), (37, 1), (43, 1), (193, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_37, List.forall_mem_cons.mpr ⟨prime_43, List.forall_mem_cons.mpr ⟨prime_193, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_4153 : Nat.Prime 4153 :=
  lucasRow (root := 5) (factors := [(2, 3), (3, 1), (173, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_173, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_5000213 : Nat.Prime 5000213 :=
  lucasRow (root := 5) (factors := [(2, 2), (7, 1), (43, 1), (4153, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_43, List.forall_mem_cons.mpr ⟨prime_4153, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_373 : Nat.Prime 373 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 1), (31, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_31, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_5088467 : Nat.Prime 5088467 :=
  lucasRow (root := 2) (factors := [(2, 1), (19, 1), (359, 1), (373, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_cons.mpr ⟨prime_359, List.forall_mem_cons.mpr ⟨prime_373, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_5177719 : Nat.Prime 5177719 :=
  lucasRow (root := 7) (factors := [(2, 1), (3, 2), (7, 1), (13, 1), (29, 1), (109, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_29, List.forall_mem_cons.mpr ⟨prime_109, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_175601 : Nat.Prime 175601 :=
  lucasRow (root := 3) (factors := [(2, 4), (5, 2), (439, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_439, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_5268031 : Nat.Prime 5268031 :=
  lucasRow (root := 6) (factors := [(2, 1), (3, 1), (5, 1), (175601, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_175601, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_5359379 : Nat.Prime 5359379 :=
  lucasRow (root := 2) (factors := [(2, 1), (1181, 1), (2269, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_1181, List.forall_mem_cons.mpr ⟨prime_2269, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_137 : Nat.Prime 137 :=
  lucasRow (root := 3) (factors := [(2, 3), (17, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_197 : Nat.Prime 197 :=
  lucasRow (root := 2) (factors := [(2, 2), (7, 2)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_5451779 : Nat.Prime 5451779 :=
  lucasRow (root := 2) (factors := [(2, 1), (101, 1), (137, 1), (197, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_101, List.forall_mem_cons.mpr ⟨prime_137, List.forall_mem_cons.mpr ⟨prime_197, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_231053 : Nat.Prime 231053 :=
  lucasRow (root := 2) (factors := [(2, 2), (47, 1), (1229, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_47, List.forall_mem_cons.mpr ⟨prime_1229, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_5545273 : Nat.Prime 5545273 :=
  lucasRow (root := 7) (factors := [(2, 3), (3, 1), (231053, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_231053, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_419 : Nat.Prime 419 :=
  lucasRow (root := 2) (factors := [(2, 1), (11, 1), (19, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_839 : Nat.Prime 839 :=
  lucasRow (root := 11) (factors := [(2, 1), (419, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_419, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_3361 : Nat.Prime 3361 :=
  lucasRow (root := 22) (factors := [(2, 5), (3, 1), (5, 1), (7, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_5639759 : Nat.Prime 5639759 :=
  lucasRow (root := 11) (factors := [(2, 1), (839, 1), (3361, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_839, List.forall_mem_cons.mpr ⟨prime_3361, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_5431 : Nat.Prime 5431 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (5, 1), (181, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_181, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_32587 : Nat.Prime 32587 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 1), (5431, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5431, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_130349 : Nat.Prime 130349 :=
  lucasRow (root := 2) (factors := [(2, 2), (32587, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_32587, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_5735357 : Nat.Prime 5735357 :=
  lucasRow (root := 2) (factors := [(2, 2), (11, 1), (130349, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_130349, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_972001 : Nat.Prime 972001 :=
  lucasRow (root := 22) (factors := [(2, 5), (3, 5), (5, 3)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_5832007 : Nat.Prime 5832007 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (972001, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_972001, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_5929747 : Nat.Prime 5929747 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 1), (29, 1), (53, 1), (643, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_29, List.forall_mem_cons.mpr ⟨prime_53, List.forall_mem_cons.mpr ⟨prime_643, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_19447 : Nat.Prime 19447 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (7, 1), (463, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_463, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_6028571 : Nat.Prime 6028571 :=
  lucasRow (root := 6) (factors := [(2, 1), (5, 1), (31, 1), (19447, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_31, List.forall_mem_cons.mpr ⟨prime_19447, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_6128491 : Nat.Prime 6128491 :=
  lucasRow (root := 10) (factors := [(2, 1), (3, 1), (5, 1), (67, 1), (3049, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_67, List.forall_mem_cons.mpr ⟨prime_3049, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_1038251 : Nat.Prime 1038251 :=
  lucasRow (root := 2) (factors := [(2, 1), (5, 3), (4153, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_4153, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_6229507 : Nat.Prime 6229507 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 1), (1038251, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_1038251, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_673 : Nat.Prime 673 :=
  lucasRow (root := 5) (factors := [(2, 5), (3, 1), (7, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_75377 : Nat.Prime 75377 :=
  lucasRow (root := 3) (factors := [(2, 4), (7, 1), (673, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_673, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_6331669 : Nat.Prime 6331669 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 1), (7, 1), (75377, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_75377, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_9463 : Nat.Prime 9463 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (19, 1), (83, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_cons.mpr ⟨prime_83, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_321743 : Nat.Prime 321743 :=
  lucasRow (root := 5) (factors := [(2, 1), (17, 1), (9463, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_cons.mpr ⟨prime_9463, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_6434861 : Nat.Prime 6434861 :=
  lucasRow (root := 3) (factors := [(2, 2), (5, 1), (321743, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_321743, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_20959 : Nat.Prime 20959 :=
  lucasRow (root := 7) (factors := [(2, 1), (3, 1), (7, 1), (499, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_499, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_6539209 : Nat.Prime 6539209 :=
  lucasRow (root := 7) (factors := [(2, 3), (3, 1), (13, 1), (20959, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_20959, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_1249 : Nat.Prime 1249 :=
  lucasRow (root := 7) (factors := [(2, 5), (3, 1), (13, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_6644681 : Nat.Prime 6644681 :=
  lucasRow (root := 11) (factors := [(2, 3), (5, 1), (7, 1), (19, 1), (1249, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_cons.mpr ⟨prime_1249, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_35533 : Nat.Prime 35533 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 3), (7, 1), (47, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_47, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_6751271 : Nat.Prime 6751271 :=
  lucasRow (root := 13) (factors := [(2, 1), (5, 1), (19, 1), (35533, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_cons.mpr ⟨prime_35533, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_25981 : Nat.Prime 25981 :=
  lucasRow (root := 11) (factors := [(2, 2), (3, 1), (5, 1), (433, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_433, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_571583 : Nat.Prime 571583 :=
  lucasRow (root := 5) (factors := [(2, 1), (11, 1), (25981, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_25981, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_1143167 : Nat.Prime 1143167 :=
  lucasRow (root := 5) (factors := [(2, 1), (571583, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_571583, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_6859003 : Nat.Prime 6859003 :=
  lucasRow (root := 5) (factors := [(2, 1), (3, 1), (1143167, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_1143167, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_971 : Nat.Prime 971 :=
  lucasRow (root := 6) (factors := [(2, 1), (5, 1), (97, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_97, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_6967897 : Nat.Prime 6967897 :=
  lucasRow (root := 5) (factors := [(2, 3), (3, 1), (13, 1), (23, 1), (971, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_23, List.forall_mem_cons.mpr ⟨prime_971, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_1769473 : Nat.Prime 1769473 :=
  lucasRow (root := 5) (factors := [(2, 16), (3, 3)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_7077893 : Nat.Prime 7077893 :=
  lucasRow (root := 2) (factors := [(2, 2), (1769473, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_1769473, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_431 : Nat.Prime 431 :=
  lucasRow (root := 7) (factors := [(2, 1), (5, 1), (43, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_43, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_7189081 : Nat.Prime 7189081 :=
  lucasRow (root := 19) (factors := [(2, 3), (3, 1), (5, 1), (139, 1), (431, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_139, List.forall_mem_cons.mpr ⟨prime_431, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_1049 : Nat.Prime 1049 :=
  lucasRow (root := 3) (factors := [(2, 3), (131, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_131, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_20981 : Nat.Prime 20981 :=
  lucasRow (root := 2) (factors := [(2, 2), (5, 1), (1049, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_1049, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_7301389 : Nat.Prime 7301389 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 1), (29, 1), (20981, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_29, List.forall_mem_cons.mpr ⟨prime_20981, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_199 : Nat.Prime 199 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 2), (11, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_53731 : Nat.Prime 53731 :=
  lucasRow (root := 12) (factors := [(2, 1), (3, 3), (5, 1), (199, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_199, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_7414879 : Nat.Prime 7414879 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (23, 1), (53731, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_23, List.forall_mem_cons.mpr ⟨prime_53731, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_13841 : Nat.Prime 13841 :=
  lucasRow (root := 6) (factors := [(2, 4), (5, 1), (173, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_173, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_110729 : Nat.Prime 110729 :=
  lucasRow (root := 3) (factors := [(2, 3), (13841, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_13841, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_7529573 : Nat.Prime 7529573 :=
  lucasRow (root := 2) (factors := [(2, 2), (17, 1), (110729, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_cons.mpr ⟨prime_110729, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_6277 : Nat.Prime 6277 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 1), (523, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_523, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_7645387 : Nat.Prime 7645387 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (7, 1), (29, 1), (6277, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_29, List.forall_mem_cons.mpr ⟨prime_6277, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_1940599 : Nat.Prime 1940599 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 6), (11, 3)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_7762397 : Nat.Prime 7762397 :=
  lucasRow (root := 2) (factors := [(2, 2), (1940599, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_1940599, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_3001 : Nat.Prime 3001 :=
  lucasRow (root := 14) (factors := [(2, 3), (3, 1), (5, 3)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_7880627 : Nat.Prime 7880627 :=
  lucasRow (root := 2) (factors := [(2, 1), (13, 1), (101, 1), (3001, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_101, List.forall_mem_cons.mpr ⟨prime_3001, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_9901 : Nat.Prime 9901 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 2), (5, 2), (11, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_8000009 : Nat.Prime 8000009 :=
  lucasRow (root := 3) (factors := [(2, 3), (101, 1), (9901, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_101, List.forall_mem_cons.mpr ⟨prime_9901, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_48337 : Nat.Prime 48337 :=
  lucasRow (root := 10) (factors := [(2, 4), (3, 1), (19, 1), (53, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_cons.mpr ⟨prime_53, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_8120617 : Nat.Prime 8120617 :=
  lucasRow (root := 5) (factors := [(2, 3), (3, 1), (7, 1), (48337, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_48337, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_24977 : Nat.Prime 24977 :=
  lucasRow (root := 3) (factors := [(2, 4), (7, 1), (223, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_223, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_8242411 : Nat.Prime 8242411 :=
  lucasRow (root := 10) (factors := [(2, 1), (3, 1), (5, 1), (11, 1), (24977, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_24977, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_13669 : Nat.Prime 13669 :=
  lucasRow (root := 6) (factors := [(2, 2), (3, 1), (17, 1), (67, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_cons.mpr ⟨prime_67, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_464747 : Nat.Prime 464747 :=
  lucasRow (root := 2) (factors := [(2, 1), (17, 1), (13669, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_cons.mpr ⟨prime_13669, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_8365447 : Nat.Prime 8365447 :=
  lucasRow (root := 37) (factors := [(2, 1), (3, 2), (464747, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_464747, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_8489729 : Nat.Prime 8489729 :=
  lucasRow (root := 3) (factors := [(2, 8), (13, 1), (2551, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_2551, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_2087 : Nat.Prime 2087 :=
  lucasRow (root := 5) (factors := [(2, 1), (7, 1), (149, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_149, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_8615137 : Nat.Prime 8615137 :=
  lucasRow (root := 5) (factors := [(2, 5), (3, 1), (43, 1), (2087, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_43, List.forall_mem_cons.mpr ⟨prime_2087, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_929 : Nat.Prime 929 :=
  lucasRow (root := 3) (factors := [(2, 5), (29, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_29, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_7433 : Nat.Prime 7433 :=
  lucasRow (root := 3) (factors := [(2, 3), (929, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_929, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_14867 : Nat.Prime 14867 :=
  lucasRow (root := 2) (factors := [(2, 1), (7433, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7433, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_208139 : Nat.Prime 208139 :=
  lucasRow (root := 2) (factors := [(2, 1), (7, 1), (14867, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_14867, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_8741839 : Nat.Prime 8741839 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (7, 1), (208139, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_208139, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_443 : Nat.Prime 443 :=
  lucasRow (root := 2) (factors := [(2, 1), (13, 1), (17, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_8869747 : Nat.Prime 8869747 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (47, 1), (71, 1), (443, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_47, List.forall_mem_cons.mpr ⟨prime_71, List.forall_mem_cons.mpr ⟨prime_443, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_1483 : Nat.Prime 1483 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 1), (13, 1), (19, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_121607 : Nat.Prime 121607 :=
  lucasRow (root := 5) (factors := [(2, 1), (41, 1), (1483, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_41, List.forall_mem_cons.mpr ⟨prime_1483, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_8998919 : Nat.Prime 8998919 :=
  lucasRow (root := 13) (factors := [(2, 1), (37, 1), (121607, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_37, List.forall_mem_cons.mpr ⟨prime_121607, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_9129331 : Nat.Prime 9129331 :=
  lucasRow (root := 15) (factors := [(2, 1), (3, 2), (5, 1), (7, 1), (43, 1), (337, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_43, List.forall_mem_cons.mpr ⟨prime_337, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_9769 : Nat.Prime 9769 :=
  lucasRow (root := 13) (factors := [(2, 3), (3, 1), (11, 1), (37, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_37, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_9261013 : Nat.Prime 9261013 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 1), (79, 1), (9769, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_79, List.forall_mem_cons.mpr ⟨prime_9769, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_1087 : Nat.Prime 1087 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (181, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_181, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_4349 : Nat.Prime 4349 :=
  lucasRow (root := 2) (factors := [(2, 2), (1087, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_1087, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_86981 : Nat.Prime 86981 :=
  lucasRow (root := 2) (factors := [(2, 2), (5, 1), (4349, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_4349, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_9393949 : Nat.Prime 9393949 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 3), (86981, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_86981, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_952813 : Nat.Prime 952813 :=
  lucasRow (root := 5) (factors := [(2, 2), (3, 2), (7, 1), (19, 1), (199, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_cons.mpr ⟨prime_199, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_9528131 : Nat.Prime 9528131 :=
  lucasRow (root := 2) (factors := [(2, 1), (5, 1), (952813, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_952813, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_9781 : Nat.Prime 9781 :=
  lucasRow (root := 6) (factors := [(2, 2), (3, 1), (5, 1), (163, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_163, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_9663629 : Nat.Prime 9663629 :=
  lucasRow (root := 2) (factors := [(2, 2), (13, 1), (19, 1), (9781, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_cons.mpr ⟨prime_9781, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_571 : Nat.Prime 571 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (5, 1), (19, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_5711 : Nat.Prime 5711 :=
  lucasRow (root := 19) (factors := [(2, 1), (5, 1), (571, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_571, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_34267 : Nat.Prime 34267 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 1), (5711, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5711, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_9800363 : Nat.Prime 9800363 :=
  lucasRow (root := 2) (factors := [(2, 1), (11, 1), (13, 1), (34267, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_34267, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_9938377 : Nat.Prime 9938377 :=
  lucasRow (root := 5) (factors := [(2, 3), (3, 4), (7, 2), (313, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_313, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_613 : Nat.Prime 613 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 2), (17, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_10077721 : Nat.Prime 10077721 :=
  lucasRow (root := 7) (factors := [(2, 3), (3, 1), (5, 1), (137, 1), (613, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_137, List.forall_mem_cons.mpr ⟨prime_613, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_5109161 : Nat.Prime 5109161 :=
  lucasRow (root := 3) (factors := [(2, 3), (5, 1), (7, 1), (71, 1), (257, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_71, List.forall_mem_cons.mpr ⟨prime_257, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_10218323 : Nat.Prime 10218323 :=
  lucasRow (root := 2) (factors := [(2, 1), (5109161, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5109161, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_10360241 : Nat.Prime 10360241 :=
  lucasRow (root := 3) (factors := [(2, 4), (5, 1), (11, 1), (61, 1), (193, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_61, List.forall_mem_cons.mpr ⟨prime_193, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_47743 : Nat.Prime 47743 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (73, 1), (109, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_73, List.forall_mem_cons.mpr ⟨prime_109, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_10503461 : Nat.Prime 10503461 :=
  lucasRow (root := 3) (factors := [(2, 2), (5, 1), (11, 1), (47743, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_47743, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_997 : Nat.Prime 997 :=
  lucasRow (root := 7) (factors := [(2, 2), (3, 1), (83, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_83, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_177467 : Nat.Prime 177467 :=
  lucasRow (root := 2) (factors := [(2, 1), (89, 1), (997, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_89, List.forall_mem_cons.mpr ⟨prime_997, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_10648021 : Nat.Prime 10648021 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 1), (5, 1), (177467, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_177467, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_263 : Nat.Prime 263 :=
  lucasRow (root := 5) (factors := [(2, 1), (131, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_131, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_29983 : Nat.Prime 29983 :=
  lucasRow (root := 5) (factors := [(2, 1), (3, 1), (19, 1), (263, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_cons.mpr ⟨prime_263, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_179899 : Nat.Prime 179899 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 1), (29983, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_29983, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_10793941 : Nat.Prime 10793941 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 1), (5, 1), (179899, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_179899, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_12211 : Nat.Prime 12211 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 1), (5, 1), (11, 1), (37, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_37, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_5470529 : Nat.Prime 5470529 :=
  lucasRow (root := 6) (factors := [(2, 6), (7, 1), (12211, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_12211, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_10941059 : Nat.Prime 10941059 :=
  lucasRow (root := 2) (factors := [(2, 1), (5470529, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5470529, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_11089577 : Nat.Prime 11089577 :=
  lucasRow (root := 3) (factors := [(2, 3), (17, 1), (73, 1), (1117, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_cons.mpr ⟨prime_73, List.forall_mem_cons.mpr ⟨prime_1117, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_11239427 : Nat.Prime 11239427 :=
  lucasRow (root := 2) (factors := [(2, 1), (11, 1), (43, 1), (109, 2)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_43, List.forall_mem_cons.mpr ⟨prime_109, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_1531 : Nat.Prime 1531 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 2), (5, 1), (17, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_11390641 : Nat.Prime 11390641 :=
  lucasRow (root := 7) (factors := [(2, 4), (3, 1), (5, 1), (31, 1), (1531, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_31, List.forall_mem_cons.mpr ⟨prime_1531, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_4933 : Nat.Prime 4933 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 2), (137, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_137, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_1923871 : Nat.Prime 1923871 :=
  lucasRow (root := 6) (factors := [(2, 1), (3, 1), (5, 1), (13, 1), (4933, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_4933, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_11543227 : Nat.Prime 11543227 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 1), (1923871, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_1923871, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_3271 : Nat.Prime 3271 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (5, 1), (109, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_109, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_11697097 : Nat.Prime 11697097 :=
  lucasRow (root := 7) (factors := [(2, 3), (3, 1), (149, 1), (3271, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_149, List.forall_mem_cons.mpr ⟨prime_3271, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_11852359 : Nat.Prime 11852359 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (7, 1), (29, 1), (37, 1), (263, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_29, List.forall_mem_cons.mpr ⟨prime_37, List.forall_mem_cons.mpr ⟨prime_263, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_13463 : Nat.Prime 13463 :=
  lucasRow (root := 5) (factors := [(2, 1), (53, 1), (127, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_53, List.forall_mem_cons.mpr ⟨prime_127, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_6004499 : Nat.Prime 6004499 :=
  lucasRow (root := 2) (factors := [(2, 1), (223, 1), (13463, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_223, List.forall_mem_cons.mpr ⟨prime_13463, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_12008999 : Nat.Prime 12008999 :=
  lucasRow (root := 7) (factors := [(2, 1), (6004499, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_6004499, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_1873 : Nat.Prime 1873 :=
  lucasRow (root := 10) (factors := [(2, 4), (3, 2), (13, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_12167009 : Nat.Prime 12167009 :=
  lucasRow (root := 6) (factors := [(2, 5), (7, 1), (29, 1), (1873, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_29, List.forall_mem_cons.mpr ⟨prime_1873, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_12326393 : Nat.Prime 12326393 :=
  lucasRow (root := 3) (factors := [(2, 3), (13, 1), (29, 1), (61, 1), (67, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_29, List.forall_mem_cons.mpr ⟨prime_61, List.forall_mem_cons.mpr ⟨prime_67, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_4447 : Nat.Prime 4447 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 2), (13, 1), (19, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_12487177 : Nat.Prime 12487177 :=
  lucasRow (root := 7) (factors := [(2, 3), (3, 3), (13, 1), (4447, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_4447, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_227 : Nat.Prime 227 :=
  lucasRow (root := 2) (factors := [(2, 1), (113, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_113, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_13931 : Nat.Prime 13931 :=
  lucasRow (root := 2) (factors := [(2, 1), (5, 1), (7, 1), (199, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_199, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_12649349 : Nat.Prime 12649349 :=
  lucasRow (root := 2) (factors := [(2, 2), (227, 1), (13931, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_227, List.forall_mem_cons.mpr ⟨prime_13931, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_1439 : Nat.Prime 1439 :=
  lucasRow (root := 7) (factors := [(2, 1), (719, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_719, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_120877 : Nat.Prime 120877 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 1), (7, 1), (1439, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_1439, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_12812963 : Nat.Prime 12812963 :=
  lucasRow (root := 2) (factors := [(2, 1), (53, 1), (120877, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_53, List.forall_mem_cons.mpr ⟨prime_120877, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_6488939 : Nat.Prime 6488939 :=
  lucasRow (root := 2) (factors := [(2, 1), (59, 1), (127, 1), (433, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_59, List.forall_mem_cons.mpr ⟨prime_127, List.forall_mem_cons.mpr ⟨prime_433, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_12977879 : Nat.Prime 12977879 :=
  lucasRow (root := 13) (factors := [(2, 1), (6488939, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_6488939, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_6572129 : Nat.Prime 6572129 :=
  lucasRow (root := 3) (factors := [(2, 5), (59, 3)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_59, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_13144259 : Nat.Prime 13144259 :=
  lucasRow (root := 2) (factors := [(2, 1), (6572129, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_6572129, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_277 : Nat.Prime 277 :=
  lucasRow (root := 5) (factors := [(2, 2), (3, 1), (23, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_23, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_6007 : Nat.Prime 6007 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (7, 1), (11, 1), (13, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_24029 : Nat.Prime 24029 :=
  lucasRow (root := 2) (factors := [(2, 2), (6007, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_6007, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_13312067 : Nat.Prime 13312067 :=
  lucasRow (root := 2) (factors := [(2, 1), (277, 1), (24029, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_277, List.forall_mem_cons.mpr ⟨prime_24029, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_823 : Nat.Prime 823 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (137, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_137, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_24691 : Nat.Prime 24691 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 1), (5, 1), (823, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_823, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_13481287 : Nat.Prime 13481287 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (7, 1), (13, 1), (24691, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_24691, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_682597 : Nat.Prime 682597 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 2), (67, 1), (283, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_67, List.forall_mem_cons.mpr ⟨prime_283, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_6825971 : Nat.Prime 6825971 :=
  lucasRow (root := 2) (factors := [(2, 1), (5, 1), (682597, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_682597, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_13651943 : Nat.Prime 13651943 :=
  lucasRow (root := 5) (factors := [(2, 1), (6825971, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_6825971, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_593 : Nat.Prime 593 :=
  lucasRow (root := 3) (factors := [(2, 4), (37, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_37, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_13824017 : Nat.Prime 13824017 :=
  lucasRow (root := 3) (factors := [(2, 4), (31, 1), (47, 1), (593, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_31, List.forall_mem_cons.mpr ⟨prime_47, List.forall_mem_cons.mpr ⟨prime_593, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_13997537 : Nat.Prime 13997537 :=
  lucasRow (root := 5) (factors := [(2, 5), (7, 2), (79, 1), (113, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_79, List.forall_mem_cons.mpr ⟨prime_113, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_69473 : Nat.Prime 69473 :=
  lucasRow (root := 3) (factors := [(2, 5), (13, 1), (167, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_167, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_14172493 : Nat.Prime 14172493 :=
  lucasRow (root := 6) (factors := [(2, 2), (3, 1), (17, 1), (69473, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_cons.mpr ⟨prime_69473, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_14348909 : Nat.Prime 14348909 :=
  lucasRow (root := 2) (factors := [(2, 2), (7, 1), (31, 1), (61, 1), (271, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_31, List.forall_mem_cons.mpr ⟨prime_61, List.forall_mem_cons.mpr ⟨prime_271, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_14526793 : Nat.Prime 14526793 :=
  lucasRow (root := 10) (factors := [(2, 3), (3, 2), (7, 1), (19, 1), (37, 1), (41, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_cons.mpr ⟨prime_37, List.forall_mem_cons.mpr ⟨prime_41, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_19927 : Nat.Prime 19927 :=
  lucasRow (root := 6) (factors := [(2, 1), (3, 5), (41, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_41, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_14706127 : Nat.Prime 14706127 :=
  lucasRow (root := 7) (factors := [(2, 1), (3, 2), (41, 1), (19927, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_41, List.forall_mem_cons.mpr ⟨prime_19927, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_354451 : Nat.Prime 354451 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 1), (5, 2), (17, 1), (139, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_cons.mpr ⟨prime_139, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_14886943 : Nat.Prime 14886943 :=
  lucasRow (root := 5) (factors := [(2, 1), (3, 1), (7, 1), (354451, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_354451, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_353 : Nat.Prime 353 :=
  lucasRow (root := 3) (factors := [(2, 5), (11, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_40949 : Nat.Prime 40949 :=
  lucasRow (root := 2) (factors := [(2, 2), (29, 1), (353, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_29, List.forall_mem_cons.mpr ⟨prime_353, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_15069233 : Nat.Prime 15069233 :=
  lucasRow (root := 3) (factors := [(2, 4), (23, 1), (40949, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_23, List.forall_mem_cons.mpr ⟨prime_40949, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_15253009 : Nat.Prime 15253009 :=
  lucasRow (root := 11) (factors := [(2, 4), (3, 1), (317771, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_317771, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_1669 : Nat.Prime 1669 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 1), (139, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_139, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_15438251 : Nat.Prime 15438251 :=
  lucasRow (root := 2) (factors := [(2, 1), (5, 3), (37, 1), (1669, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_37, List.forall_mem_cons.mpr ⟨prime_1669, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_2539 : Nat.Prime 2539 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 3), (47, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_47, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_15625007 : Nat.Prime 15625007 :=
  lucasRow (root := 5) (factors := [(2, 1), (17, 1), (181, 1), (2539, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_cons.mpr ⟨prime_181, List.forall_mem_cons.mpr ⟨prime_2539, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_1021 : Nat.Prime 1021 :=
  lucasRow (root := 10) (factors := [(2, 2), (3, 1), (5, 1), (17, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_1976657 : Nat.Prime 1976657 :=
  lucasRow (root := 3) (factors := [(2, 4), (11, 2), (1021, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_1021, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_15813257 : Nat.Prime 15813257 :=
  lucasRow (root := 3) (factors := [(2, 3), (1976657, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_1976657, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_24247 : Nat.Prime 24247 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 3), (449, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_449, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_16003021 : Nat.Prime 16003021 :=
  lucasRow (root := 7) (factors := [(2, 2), (3, 1), (5, 1), (11, 1), (24247, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_24247, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_1201 : Nat.Prime 1201 :=
  lucasRow (root := 11) (factors := [(2, 4), (3, 1), (5, 2)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_3371 : Nat.Prime 3371 :=
  lucasRow (root := 2) (factors := [(2, 1), (5, 1), (337, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_337, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_8097143 : Nat.Prime 8097143 :=
  lucasRow (root := 5) (factors := [(2, 1), (1201, 1), (3371, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_1201, List.forall_mem_cons.mpr ⟨prime_3371, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_16194287 : Nat.Prime 16194287 :=
  lucasRow (root := 5) (factors := [(2, 1), (8097143, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_8097143, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_4877 : Nat.Prime 4877 :=
  lucasRow (root := 2) (factors := [(2, 2), (23, 1), (53, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_23, List.forall_mem_cons.mpr ⟨prime_53, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_68279 : Nat.Prime 68279 :=
  lucasRow (root := 7) (factors := [(2, 1), (7, 1), (4877, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_4877, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_136559 : Nat.Prime 136559 :=
  lucasRow (root := 11) (factors := [(2, 1), (68279, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_68279, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_16387081 : Nat.Prime 16387081 :=
  lucasRow (root := 38) (factors := [(2, 3), (3, 1), (5, 1), (136559, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_136559, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_3433 : Nat.Prime 3433 :=
  lucasRow (root := 5) (factors := [(2, 3), (3, 1), (11, 1), (13, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_16581391 : Nat.Prime 16581391 :=
  lucasRow (root := 13) (factors := [(2, 1), (3, 1), (5, 1), (7, 1), (23, 1), (3433, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_23, List.forall_mem_cons.mpr ⟨prime_3433, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_3541 : Nat.Prime 3541 :=
  lucasRow (root := 7) (factors := [(2, 2), (3, 1), (5, 1), (59, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_59, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_16777259 : Nat.Prime 16777259 :=
  lucasRow (root := 2) (factors := [(2, 1), (23, 1), (103, 1), (3541, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_23, List.forall_mem_cons.mpr ⟨prime_103, List.forall_mem_cons.mpr ⟨prime_3541, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_1697461 : Nat.Prime 1697461 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 1), (5, 1), (19, 1), (1489, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_cons.mpr ⟨prime_1489, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_16974611 : Nat.Prime 16974611 :=
  lucasRow (root := 2) (factors := [(2, 1), (5, 1), (1697461, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_1697461, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_8586761 : Nat.Prime 8586761 :=
  lucasRow (root := 3) (factors := [(2, 3), (5, 1), (7, 2), (13, 1), (337, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_337, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_17173523 : Nat.Prime 17173523 :=
  lucasRow (root := 2) (factors := [(2, 1), (8586761, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_8586761, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_2549 : Nat.Prime 2549 :=
  lucasRow (root := 2) (factors := [(2, 2), (7, 2), (13, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_4343497 : Nat.Prime 4343497 :=
  lucasRow (root := 5) (factors := [(2, 3), (3, 1), (71, 1), (2549, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_71, List.forall_mem_cons.mpr ⟨prime_2549, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_17373989 : Nat.Prime 17373989 :=
  lucasRow (root := 2) (factors := [(2, 2), (4343497, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_4343497, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_366167 : Nat.Prime 366167 :=
  lucasRow (root := 5) (factors := [(2, 1), (223, 1), (821, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_223, List.forall_mem_cons.mpr ⟨prime_821, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_17576017 : Nat.Prime 17576017 :=
  lucasRow (root := 5) (factors := [(2, 4), (3, 1), (366167, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_366167, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_1289 : Nat.Prime 1289 :=
  lucasRow (root := 6) (factors := [(2, 3), (7, 1), (23, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_23, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_10313 : Nat.Prime 10313 :=
  lucasRow (root := 3) (factors := [(2, 3), (1289, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_1289, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_17779613 : Nat.Prime 17779613 :=
  lucasRow (root := 2) (factors := [(2, 2), (431, 1), (10313, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_431, List.forall_mem_cons.mpr ⟨prime_10313, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_811 : Nat.Prime 811 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 4), (5, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_1498729 : Nat.Prime 1498729 :=
  lucasRow (root := 13) (factors := [(2, 3), (3, 1), (7, 1), (11, 1), (811, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_811, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_17984749 : Nat.Prime 17984749 :=
  lucasRow (root := 10) (factors := [(2, 2), (3, 1), (1498729, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_1498729, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_18191449 : Nat.Prime 18191449 :=
  lucasRow (root := 21) (factors := [(2, 3), (3, 2), (11, 1), (103, 1), (223, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_103, List.forall_mem_cons.mpr ⟨prime_223, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_233 : Nat.Prime 233 :=
  lucasRow (root := 3) (factors := [(2, 3), (29, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_29, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_9787 : Nat.Prime 9787 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (7, 1), (233, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_233, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_97871 : Nat.Prime 97871 :=
  lucasRow (root := 7) (factors := [(2, 1), (5, 1), (9787, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_9787, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_18399749 : Nat.Prime 18399749 :=
  lucasRow (root := 2) (factors := [(2, 2), (47, 1), (97871, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_47, List.forall_mem_cons.mpr ⟨prime_97871, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_25423 : Nat.Prime 25423 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (19, 1), (223, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_cons.mpr ⟨prime_223, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_18609637 : Nat.Prime 18609637 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 1), (61, 1), (25423, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_61, List.forall_mem_cons.mpr ⟨prime_25423, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_24443 : Nat.Prime 24443 :=
  lucasRow (root := 2) (factors := [(2, 1), (11, 2), (101, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_101, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_18821111 : Nat.Prime 18821111 :=
  lucasRow (root := 7) (factors := [(2, 1), (5, 1), (7, 1), (11, 1), (24443, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_24443, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_2339 : Nat.Prime 2339 :=
  lucasRow (root := 2) (factors := [(2, 1), (7, 1), (167, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_167, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_4679 : Nat.Prime 4679 :=
  lucasRow (root := 11) (factors := [(2, 1), (2339, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_2339, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_19034173 : Nat.Prime 19034173 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 2), (113, 1), (4679, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_113, List.forall_mem_cons.mpr ⟨prime_4679, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_31147 : Nat.Prime 31147 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 1), (29, 1), (179, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_29, List.forall_mem_cons.mpr ⟨prime_179, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_19248847 : Nat.Prime 19248847 :=
  lucasRow (root := 6) (factors := [(2, 1), (3, 1), (103, 1), (31147, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_103, List.forall_mem_cons.mpr ⟨prime_31147, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_19465129 : Nat.Prime 19465129 :=
  lucasRow (root := 7) (factors := [(2, 3), (3, 2), (409, 1), (661, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_409, List.forall_mem_cons.mpr ⟨prime_661, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_797 : Nat.Prime 797 :=
  lucasRow (root := 2) (factors := [(2, 2), (199, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_199, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_66949 : Nat.Prime 66949 :=
  lucasRow (root := 10) (factors := [(2, 2), (3, 1), (7, 1), (797, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_797, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_19683007 : Nat.Prime 19683007 :=
  lucasRow (root := 5) (factors := [(2, 1), (3, 1), (7, 2), (66949, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_66949, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_8419 : Nat.Prime 8419 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (23, 1), (61, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_23, List.forall_mem_cons.mpr ⟨prime_61, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_19902517 : Nat.Prime 19902517 :=
  lucasRow (root := 7) (factors := [(2, 2), (3, 1), (197, 1), (8419, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_197, List.forall_mem_cons.mpr ⟨prime_8419, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_8803 : Nat.Prime 8803 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 3), (163, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_163, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_20123659 : Nat.Prime 20123659 :=
  lucasRow (root := 10) (factors := [(2, 1), (3, 2), (127, 1), (8803, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_127, List.forall_mem_cons.mpr ⟨prime_8803, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_16871 : Nat.Prime 16871 :=
  lucasRow (root := 17) (factors := [(2, 1), (5, 1), (7, 1), (241, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_241, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_20346427 : Nat.Prime 20346427 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 2), (67, 1), (16871, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_67, List.forall_mem_cons.mpr ⟨prime_16871, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_6211 : Nat.Prime 6211 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 3), (5, 1), (23, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_23, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_3428473 : Nat.Prime 3428473 :=
  lucasRow (root := 5) (factors := [(2, 3), (3, 1), (23, 1), (6211, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_23, List.forall_mem_cons.mpr ⟨prime_6211, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_20570839 : Nat.Prime 20570839 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (3428473, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_3428473, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_383 : Nat.Prime 383 :=
  lucasRow (root := 5) (factors := [(2, 1), (191, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_191, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_20796901 : Nat.Prime 20796901 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 1), (5, 2), (181, 1), (383, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_181, List.forall_mem_cons.mpr ⟨prime_383, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_5153 : Nat.Prime 5153 :=
  lucasRow (root := 5) (factors := [(2, 5), (7, 1), (23, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_23, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_61837 : Nat.Prime 61837 :=
  lucasRow (root := 6) (factors := [(2, 2), (3, 1), (5153, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5153, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_21024581 : Nat.Prime 21024581 :=
  lucasRow (root := 2) (factors := [(2, 2), (5, 1), (17, 1), (61837, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_cons.mpr ⟨prime_61837, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_21253937 : Nat.Prime 21253937 :=
  lucasRow (root := 5) (factors := [(2, 4), (11, 1), (197, 1), (613, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_197, List.forall_mem_cons.mpr ⟨prime_613, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_11779 : Nat.Prime 11779 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 1), (13, 1), (151, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_151, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_282697 : Nat.Prime 282697 :=
  lucasRow (root := 11) (factors := [(2, 3), (3, 1), (11779, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_11779, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_21484973 : Nat.Prime 21484973 :=
  lucasRow (root := 2) (factors := [(2, 2), (19, 1), (282697, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_cons.mpr ⟨prime_282697, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_3671 : Nat.Prime 3671 :=
  lucasRow (root := 13) (factors := [(2, 1), (5, 1), (367, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_367, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_3619607 : Nat.Prime 3619607 :=
  lucasRow (root := 10) (factors := [(2, 1), (17, 1), (29, 1), (3671, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_cons.mpr ⟨prime_29, List.forall_mem_cons.mpr ⟨prime_3671, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_21717643 : Nat.Prime 21717643 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (3619607, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_3619607, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_9239 : Nat.Prime 9239 :=
  lucasRow (root := 19) (factors := [(2, 1), (31, 1), (149, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_31, List.forall_mem_cons.mpr ⟨prime_149, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_166303 : Nat.Prime 166303 :=
  lucasRow (root := 7) (factors := [(2, 1), (3, 2), (9239, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_9239, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_3658667 : Nat.Prime 3658667 :=
  lucasRow (root := 2) (factors := [(2, 1), (11, 1), (166303, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_166303, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_21952003 : Nat.Prime 21952003 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 1), (3658667, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_3658667, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_701 : Nat.Prime 701 :=
  lucasRow (root := 2) (factors := [(2, 2), (5, 2), (7, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_22188053 : Nat.Prime 22188053 :=
  lucasRow (root := 2) (factors := [(2, 2), (41, 1), (193, 1), (701, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_41, List.forall_mem_cons.mpr ⟨prime_193, List.forall_mem_cons.mpr ⟨prime_701, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_108863 : Nat.Prime 108863 :=
  lucasRow (root := 5) (factors := [(2, 1), (13, 1), (53, 1), (79, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_53, List.forall_mem_cons.mpr ⟨prime_79, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_22425779 : Nat.Prime 22425779 :=
  lucasRow (root := 2) (factors := [(2, 1), (103, 1), (108863, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_103, List.forall_mem_cons.mpr ⟨prime_108863, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_251 : Nat.Prime 251 :=
  lucasRow (root := 6) (factors := [(2, 1), (5, 3)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_503 : Nat.Prime 503 :=
  lucasRow (root := 5) (factors := [(2, 1), (251, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_251, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_751 : Nat.Prime 751 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (5, 3)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_2266519 : Nat.Prime 2266519 :=
  lucasRow (root := 13) (factors := [(2, 1), (3, 1), (503, 1), (751, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_503, List.forall_mem_cons.mpr ⟨prime_751, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_22665191 : Nat.Prime 22665191 :=
  lucasRow (root := 23) (factors := [(2, 1), (5, 1), (2266519, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_2266519, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_11453153 : Nat.Prime 11453153 :=
  lucasRow (root := 3) (factors := [(2, 5), (71, 3)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_71, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_22906307 : Nat.Prime 22906307 :=
  lucasRow (root := 2) (factors := [(2, 1), (11453153, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_11453153, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_23149153 : Nat.Prime 23149153 :=
  lucasRow (root := 5) (factors := [(2, 5), (3, 5), (13, 1), (229, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_229, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_1949471 : Nat.Prime 1949471 :=
  lucasRow (root := 41) (factors := [(2, 1), (5, 1), (383, 1), (509, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_383, List.forall_mem_cons.mpr ⟨prime_509, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_3898943 : Nat.Prime 3898943 :=
  lucasRow (root := 5) (factors := [(2, 1), (1949471, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_1949471, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_23393659 : Nat.Prime 23393659 :=
  lucasRow (root := 10) (factors := [(2, 1), (3, 1), (3898943, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_3898943, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_27361 : Nat.Prime 27361 :=
  lucasRow (root := 7) (factors := [(2, 5), (3, 2), (5, 1), (19, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_1313329 : Nat.Prime 1313329 :=
  lucasRow (root := 17) (factors := [(2, 4), (3, 1), (27361, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_27361, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_23639923 : Nat.Prime 23639923 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 2), (1313329, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_1313329, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_1990661 : Nat.Prime 1990661 :=
  lucasRow (root := 2) (factors := [(2, 2), (5, 1), (7, 1), (59, 1), (241, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_59, List.forall_mem_cons.mpr ⟨prime_241, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_23887933 : Nat.Prime 23887933 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 1), (1990661, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_1990661, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_6034393 : Nat.Prime 6034393 :=
  lucasRow (root := 10) (factors := [(2, 3), (3, 3), (7, 1), (13, 1), (307, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_307, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_24137573 : Nat.Prime 24137573 :=
  lucasRow (root := 2) (factors := [(2, 2), (6034393, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_6034393, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_3251 : Nat.Prime 3251 :=
  lucasRow (root := 6) (factors := [(2, 1), (5, 3), (13, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_24389003 : Nat.Prime 24389003 :=
  lucasRow (root := 2) (factors := [(2, 1), (11, 2), (31, 1), (3251, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_31, List.forall_mem_cons.mpr ⟨prime_3251, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_84391 : Nat.Prime 84391 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (5, 1), (29, 1), (97, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_29, List.forall_mem_cons.mpr ⟨prime_97, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_24642173 : Nat.Prime 24642173 :=
  lucasRow (root := 2) (factors := [(2, 2), (73, 1), (84391, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_73, List.forall_mem_cons.mpr ⟨prime_84391, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_7057 : Nat.Prime 7057 :=
  lucasRow (root := 5) (factors := [(2, 4), (3, 2), (7, 2)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_24897097 : Nat.Prime 24897097 :=
  lucasRow (root := 5) (factors := [(2, 3), (3, 2), (7, 2), (7057, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_7057, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_24709 : Nat.Prime 24709 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 1), (29, 1), (71, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_29, List.forall_mem_cons.mpr ⟨prime_71, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_25153763 : Nat.Prime 25153763 :=
  lucasRow (root := 2) (factors := [(2, 1), (509, 1), (24709, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_509, List.forall_mem_cons.mpr ⟨prime_24709, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_11551 : Nat.Prime 11551 :=
  lucasRow (root := 7) (factors := [(2, 1), (3, 1), (5, 2), (7, 1), (11, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_25412201 : Nat.Prime 25412201 :=
  lucasRow (root := 3) (factors := [(2, 3), (5, 2), (11, 1), (11551, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_11551, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_2017 : Nat.Prime 2017 :=
  lucasRow (root := 5) (factors := [(2, 5), (3, 2), (7, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_12836189 : Nat.Prime 12836189 :=
  lucasRow (root := 2) (factors := [(2, 2), (37, 1), (43, 1), (2017, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_37, List.forall_mem_cons.mpr ⟨prime_43, List.forall_mem_cons.mpr ⟨prime_2017, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_25672379 : Nat.Prime 25672379 :=
  lucasRow (root := 2) (factors := [(2, 1), (12836189, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_12836189, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_18793 : Nat.Prime 18793 :=
  lucasRow (root := 5) (factors := [(2, 3), (3, 4), (29, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_29, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_25934341 : Nat.Prime 25934341 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 1), (5, 1), (23, 1), (18793, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_23, List.forall_mem_cons.mpr ⟨prime_18793, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_26198083 : Nat.Prime 26198083 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 2), (47, 1), (173, 1), (179, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_47, List.forall_mem_cons.mpr ⟨prime_173, List.forall_mem_cons.mpr ⟨prime_179, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_26463607 : Nat.Prime 26463607 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (13, 1), (157, 1), (2161, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_157, List.forall_mem_cons.mpr ⟨prime_2161, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_4243 : Nat.Prime 4243 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 1), (7, 1), (101, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_101, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_26730901 : Nat.Prime 26730901 :=
  lucasRow (root := 11) (factors := [(2, 2), (3, 2), (5, 2), (7, 1), (4243, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_4243, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_1013 : Nat.Prime 1013 :=
  lucasRow (root := 3) (factors := [(2, 2), (11, 1), (23, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_23, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_2027 : Nat.Prime 2027 :=
  lucasRow (root := 2) (factors := [(2, 1), (1013, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_1013, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_72973 : Nat.Prime 72973 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 2), (2027, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_2027, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_27000011 : Nat.Prime 27000011 :=
  lucasRow (root := 6) (factors := [(2, 1), (5, 1), (37, 1), (72973, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_37, List.forall_mem_cons.mpr ⟨prime_72973, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_2671 : Nat.Prime 2671 :=
  lucasRow (root := 7) (factors := [(2, 1), (3, 1), (5, 1), (89, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_89, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_27270911 : Nat.Prime 27270911 :=
  lucasRow (root := 13) (factors := [(2, 1), (5, 1), (1021, 1), (2671, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_1021, List.forall_mem_cons.mpr ⟨prime_2671, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_1093 : Nat.Prime 1093 :=
  lucasRow (root := 5) (factors := [(2, 2), (3, 1), (7, 1), (13, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_2754361 : Nat.Prime 2754361 :=
  lucasRow (root := 31) (factors := [(2, 3), (3, 2), (5, 1), (7, 1), (1093, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_1093, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_27543611 : Nat.Prime 27543611 :=
  lucasRow (root := 2) (factors := [(2, 1), (5, 1), (2754361, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_2754361, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_9619 : Nat.Prime 9619 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 1), (7, 1), (229, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_229, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_27818149 : Nat.Prime 27818149 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 1), (241, 1), (9619, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_241, List.forall_mem_cons.mpr ⟨prime_9619, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_4177 : Nat.Prime 4177 :=
  lucasRow (root := 5) (factors := [(2, 4), (3, 2), (29, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_29, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_28094503 : Nat.Prime 28094503 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (19, 1), (59, 1), (4177, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_cons.mpr ⟨prime_59, List.forall_mem_cons.mpr ⟨prime_4177, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_28372627 : Nat.Prime 28372627 :=
  lucasRow (root := 22) (factors := [(2, 1), (3, 3), (17, 1), (31, 1), (997, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_cons.mpr ⟨prime_31, List.forall_mem_cons.mpr ⟨prime_997, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_4775437 : Nat.Prime 4775437 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 5), (17, 3)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_28652623 : Nat.Prime 28652623 :=
  lucasRow (root := 5) (factors := [(2, 1), (3, 1), (4775437, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_4775437, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_461 : Nat.Prime 461 :=
  lucasRow (root := 2) (factors := [(2, 2), (5, 1), (23, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_23, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_13831 : Nat.Prime 13831 :=
  lucasRow (root := 6) (factors := [(2, 1), (3, 1), (5, 1), (461, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_461, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_28934453 : Nat.Prime 28934453 :=
  lucasRow (root := 2) (factors := [(2, 2), (523, 1), (13831, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_523, List.forall_mem_cons.mpr ⟨prime_13831, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_32321 : Nat.Prime 32321 :=
  lucasRow (root := 6) (factors := [(2, 6), (5, 1), (101, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_101, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_14609093 : Nat.Prime 14609093 :=
  lucasRow (root := 2) (factors := [(2, 2), (113, 1), (32321, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_113, List.forall_mem_cons.mpr ⟨prime_32321, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_29218187 : Nat.Prime 29218187 :=
  lucasRow (root := 2) (factors := [(2, 1), (14609093, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_14609093, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_29503657 : Nat.Prime 29503657 :=
  lucasRow (root := 10) (factors := [(2, 3), (3, 3), (7, 1), (13, 1), (19, 1), (79, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_cons.mpr ⟨prime_79, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_727 : Nat.Prime 727 :=
  lucasRow (root := 5) (factors := [(2, 1), (3, 1), (11, 2)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_29791007 : Nat.Prime 29791007 :=
  lucasRow (root := 5) (factors := [(2, 1), (7, 1), (727, 1), (2927, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_727, List.forall_mem_cons.mpr ⟨prime_2927, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_4591 : Nat.Prime 4591 :=
  lucasRow (root := 11) (factors := [(2, 1), (3, 3), (5, 1), (17, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_30080233 : Nat.Prime 30080233 :=
  lucasRow (root := 5) (factors := [(2, 3), (3, 2), (7, 1), (13, 1), (4591, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_4591, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_30371377 : Nat.Prime 30371377 :=
  lucasRow (root := 5) (factors := [(2, 4), (3, 1), (7, 2), (37, 1), (349, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_37, List.forall_mem_cons.mpr ⟨prime_349, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_5110717 : Nat.Prime 5110717 :=
  lucasRow (root := 7) (factors := [(2, 2), (3, 1), (13, 1), (181, 2)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_181, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_30664303 : Nat.Prime 30664303 :=
  lucasRow (root := 5) (factors := [(2, 1), (3, 1), (5110717, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5110717, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_30959167 : Nat.Prime 30959167 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (7, 1), (83, 2), (107, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_83, List.forall_mem_cons.mpr ⟨prime_107, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_8089 : Nat.Prime 8089 :=
  lucasRow (root := 17) (factors := [(2, 3), (3, 1), (337, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_337, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_31255897 : Nat.Prime 31255897 :=
  lucasRow (root := 5) (factors := [(2, 3), (3, 1), (7, 1), (23, 1), (8089, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_23, List.forall_mem_cons.mpr ⟨prime_8089, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_80909 : Nat.Prime 80909 :=
  lucasRow (root := 2) (factors := [(2, 2), (113, 1), (179, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_113, List.forall_mem_cons.mpr ⟨prime_179, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_31554511 : Nat.Prime 31554511 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (5, 1), (13, 1), (80909, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_80909, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_189613 : Nat.Prime 189613 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 2), (23, 1), (229, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_23, List.forall_mem_cons.mpr ⟨prime_229, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_758453 : Nat.Prime 758453 :=
  lucasRow (root := 2) (factors := [(2, 2), (189613, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_189613, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_31855027 : Nat.Prime 31855027 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (7, 1), (758453, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_758453, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_32157451 : Nat.Prime 32157451 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 2), (5, 2), (13, 1), (23, 1), (239, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_23, List.forall_mem_cons.mpr ⟨prime_239, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_32461777 : Nat.Prime 32461777 :=
  lucasRow (root := 5) (factors := [(2, 4), (3, 3), (163, 1), (461, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_163, List.forall_mem_cons.mpr ⟨prime_461, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_32768011 : Nat.Prime 32768011 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 3), (5, 1), (11, 2), (17, 1), (59, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_cons.mpr ⟨prime_59, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_809 : Nat.Prime 809 :=
  lucasRow (root := 3) (factors := [(2, 3), (101, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_101, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_1619 : Nat.Prime 1619 :=
  lucasRow (root := 2) (factors := [(2, 1), (809, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_809, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_33076171 : Nat.Prime 33076171 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 2), (5, 1), (227, 1), (1619, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_227, List.forall_mem_cons.mpr ⟨prime_1619, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_3967 : Nat.Prime 3967 :=
  lucasRow (root := 6) (factors := [(2, 1), (3, 1), (661, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_661, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_33386273 : Nat.Prime 33386273 :=
  lucasRow (root := 3) (factors := [(2, 5), (263, 1), (3967, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_263, List.forall_mem_cons.mpr ⟨prime_3967, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_1053071 : Nat.Prime 1053071 :=
  lucasRow (root := 13) (factors := [(2, 1), (5, 1), (31, 1), (43, 1), (79, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_31, List.forall_mem_cons.mpr ⟨prime_43, List.forall_mem_cons.mpr ⟨prime_79, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_8424569 : Nat.Prime 8424569 :=
  lucasRow (root := 3) (factors := [(2, 3), (1053071, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_1053071, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_16849139 : Nat.Prime 16849139 :=
  lucasRow (root := 2) (factors := [(2, 1), (8424569, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_8424569, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_33698279 : Nat.Prime 33698279 :=
  lucasRow (root := 17) (factors := [(2, 1), (16849139, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_16849139, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_8503057 : Nat.Prime 8503057 :=
  lucasRow (root := 5) (factors := [(2, 4), (3, 12)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_34012229 : Nat.Prime 34012229 :=
  lucasRow (root := 2) (factors := [(2, 2), (8503057, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_8503057, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_1144271 : Nat.Prime 1144271 :=
  lucasRow (root := 7) (factors := [(2, 1), (5, 1), (17, 1), (53, 1), (127, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_cons.mpr ⟨prime_53, List.forall_mem_cons.mpr ⟨prime_127, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_34328131 : Nat.Prime 34328131 :=
  lucasRow (root := 10) (factors := [(2, 1), (3, 1), (5, 1), (1144271, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_1144271, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_3464599 : Nat.Prime 3464599 :=
  lucasRow (root := 13) (factors := [(2, 1), (3, 1), (59, 1), (9787, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_59, List.forall_mem_cons.mpr ⟨prime_9787, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_34645991 : Nat.Prime 34645991 :=
  lucasRow (root := 7) (factors := [(2, 1), (5, 1), (3464599, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_3464599, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_12893 : Nat.Prime 12893 :=
  lucasRow (root := 3) (factors := [(2, 2), (11, 1), (293, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_293, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_34965817 : Nat.Prime 34965817 :=
  lucasRow (root := 7) (factors := [(2, 3), (3, 1), (113, 1), (12893, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_113, List.forall_mem_cons.mpr ⟨prime_12893, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_35287561 : Nat.Prime 35287561 :=
  lucasRow (root := 37) (factors := [(2, 3), (3, 2), (5, 1), (7, 1), (11, 1), (19, 1), (67, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_cons.mpr ⟨prime_67, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_769 : Nat.Prime 769 :=
  lucasRow (root := 11) (factors := [(2, 8), (3, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_78439 : Nat.Prime 78439 :=
  lucasRow (root := 6) (factors := [(2, 1), (3, 1), (17, 1), (769, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_cons.mpr ⟨prime_769, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_35611307 : Nat.Prime 35611307 :=
  lucasRow (root := 2) (factors := [(2, 1), (227, 1), (78439, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_227, List.forall_mem_cons.mpr ⟨prime_78439, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_863 : Nat.Prime 863 :=
  lucasRow (root := 5) (factors := [(2, 1), (431, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_431, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_35937047 : Nat.Prime 35937047 :=
  lucasRow (root := 5) (factors := [(2, 1), (47, 1), (443, 1), (863, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_47, List.forall_mem_cons.mpr ⟨prime_443, List.forall_mem_cons.mpr ⟨prime_863, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_4783 : Nat.Prime 4783 :=
  lucasRow (root := 6) (factors := [(2, 1), (3, 1), (797, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_797, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_36264707 : Nat.Prime 36264707 :=
  lucasRow (root := 2) (factors := [(2, 1), (17, 1), (223, 1), (4783, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_cons.mpr ⟨prime_223, List.forall_mem_cons.mpr ⟨prime_4783, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_26987 : Nat.Prime 26987 :=
  lucasRow (root := 2) (factors := [(2, 1), (103, 1), (131, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_103, List.forall_mem_cons.mpr ⟨prime_131, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_36594373 : Nat.Prime 36594373 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 1), (113, 1), (26987, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_113, List.forall_mem_cons.mpr ⟨prime_26987, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_4673 : Nat.Prime 4673 :=
  lucasRow (root := 3) (factors := [(2, 6), (73, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_73, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_36926047 : Nat.Prime 36926047 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 2), (439, 1), (4673, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_439, List.forall_mem_cons.mpr ⟨prime_4673, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_9241 : Nat.Prime 9241 :=
  lucasRow (root := 13) (factors := [(2, 3), (3, 1), (5, 1), (7, 1), (11, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_37259713 : Nat.Prime 37259713 :=
  lucasRow (root := 5) (factors := [(2, 6), (3, 2), (7, 1), (9241, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_9241, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_817291 : Nat.Prime 817291 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 4), (5, 1), (1009, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_1009, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_37595387 : Nat.Prime 37595387 :=
  lucasRow (root := 2) (factors := [(2, 1), (23, 1), (817291, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_23, List.forall_mem_cons.mpr ⟨prime_817291, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_512609 : Nat.Prime 512609 :=
  lucasRow (root := 3) (factors := [(2, 5), (83, 1), (193, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_83, List.forall_mem_cons.mpr ⟨prime_193, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_37933067 : Nat.Prime 37933067 :=
  lucasRow (root := 2) (factors := [(2, 1), (37, 1), (512609, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_37, List.forall_mem_cons.mpr ⟨prime_512609, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_883 : Nat.Prime 883 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 2), (7, 2)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_9568189 : Nat.Prime 9568189 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 2), (7, 1), (43, 1), (883, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_43, List.forall_mem_cons.mpr ⟨prime_883, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_38272757 : Nat.Prime 38272757 :=
  lucasRow (root := 2) (factors := [(2, 2), (9568189, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_9568189, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_238361 : Nat.Prime 238361 :=
  lucasRow (root := 3) (factors := [(2, 3), (5, 1), (59, 1), (101, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_59, List.forall_mem_cons.mpr ⟨prime_101, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_38614483 : Nat.Prime 38614483 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 4), (238361, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_238361, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_941 : Nat.Prime 941 :=
  lucasRow (root := 2) (factors := [(2, 2), (5, 1), (47, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_47, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_47051 : Nat.Prime 47051 :=
  lucasRow (root := 2) (factors := [(2, 1), (5, 2), (941, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_941, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_38958229 : Nat.Prime 38958229 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 2), (23, 1), (47051, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_23, List.forall_mem_cons.mpr ⟨prime_47051, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_31393 : Nat.Prime 31393 :=
  lucasRow (root := 5) (factors := [(2, 5), (3, 2), (109, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_109, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_39304037 : Nat.Prime 39304037 :=
  lucasRow (root := 2) (factors := [(2, 2), (313, 1), (31393, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_313, List.forall_mem_cons.mpr ⟨prime_31393, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_5521 : Nat.Prime 5521 :=
  lucasRow (root := 11) (factors := [(2, 4), (3, 1), (5, 1), (23, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_23, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_39651823 : Nat.Prime 39651823 :=
  lucasRow (root := 14) (factors := [(2, 1), (3, 3), (7, 1), (19, 1), (5521, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_cons.mpr ⟨prime_5521, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_6803 : Nat.Prime 6803 :=
  lucasRow (root := 2) (factors := [(2, 1), (19, 1), (179, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_cons.mpr ⟨prime_179, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_571453 : Nat.Prime 571453 :=
  lucasRow (root := 5) (factors := [(2, 2), (3, 1), (7, 1), (6803, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_6803, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_40001711 : Nat.Prime 40001711 :=
  lucasRow (root := 14) (factors := [(2, 1), (5, 1), (7, 1), (571453, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_571453, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_366851 : Nat.Prime 366851 :=
  lucasRow (root := 2) (factors := [(2, 1), (5, 2), (11, 1), (23, 1), (29, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_23, List.forall_mem_cons.mpr ⟨prime_29, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_40353611 : Nat.Prime 40353611 :=
  lucasRow (root := 2) (factors := [(2, 1), (5, 1), (11, 1), (366851, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_366851, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_829 : Nat.Prime 829 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 2), (23, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_23, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_102797 : Nat.Prime 102797 :=
  lucasRow (root := 2) (factors := [(2, 2), (31, 1), (829, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_31, List.forall_mem_cons.mpr ⟨prime_829, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_40707613 : Nat.Prime 40707613 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 2), (11, 1), (102797, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_102797, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_33223 : Nat.Prime 33223 :=
  lucasRow (root := 10) (factors := [(2, 1), (3, 1), (7, 2), (113, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_113, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_41063629 : Nat.Prime 41063629 :=
  lucasRow (root := 6) (factors := [(2, 2), (3, 1), (103, 1), (33223, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_103, List.forall_mem_cons.mpr ⟨prime_33223, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_1061 : Nat.Prime 1061 :=
  lucasRow (root := 2) (factors := [(2, 2), (5, 1), (53, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_53, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_129443 : Nat.Prime 129443 :=
  lucasRow (root := 2) (factors := [(2, 1), (61, 1), (1061, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_61, List.forall_mem_cons.mpr ⟨prime_1061, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_41421761 : Nat.Prime 41421761 :=
  lucasRow (root := 3) (factors := [(2, 6), (5, 1), (129443, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_129443, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_23473 : Nat.Prime 23473 :=
  lucasRow (root := 5) (factors := [(2, 4), (3, 2), (163, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_163, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_41781941 : Nat.Prime 41781941 :=
  lucasRow (root := 2) (factors := [(2, 2), (5, 1), (89, 1), (23473, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_89, List.forall_mem_cons.mpr ⟨prime_23473, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_1756009 : Nat.Prime 1756009 :=
  lucasRow (root := 13) (factors := [(2, 3), (3, 2), (29, 3)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_29, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_42144217 : Nat.Prime 42144217 :=
  lucasRow (root := 7) (factors := [(2, 3), (3, 1), (1756009, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_1756009, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_641 : Nat.Prime 641 :=
  lucasRow (root := 3) (factors := [(2, 7), (5, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_21254279 : Nat.Prime 21254279 :=
  lucasRow (root := 7) (factors := [(2, 1), (59, 1), (281, 1), (641, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_59, List.forall_mem_cons.mpr ⟨prime_281, List.forall_mem_cons.mpr ⟨prime_641, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_42508559 : Nat.Prime 42508559 :=
  lucasRow (root := 7) (factors := [(2, 1), (21254279, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_21254279, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_42875033 : Nat.Prime 42875033 :=
  lucasRow (root := 3) (factors := [(2, 3), (5359379, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5359379, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_39241 : Nat.Prime 39241 :=
  lucasRow (root := 7) (factors := [(2, 3), (3, 2), (5, 1), (109, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_109, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_43243583 : Nat.Prime 43243583 :=
  lucasRow (root := 5) (factors := [(2, 1), (19, 1), (29, 1), (39241, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_cons.mpr ⟨prime_29, List.forall_mem_cons.mpr ⟨prime_39241, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_21807113 : Nat.Prime 21807113 :=
  lucasRow (root := 3) (factors := [(2, 3), (101, 1), (137, 1), (197, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_101, List.forall_mem_cons.mpr ⟨prime_137, List.forall_mem_cons.mpr ⟨prime_197, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_43614227 : Nat.Prime 43614227 :=
  lucasRow (root := 2) (factors := [(2, 1), (21807113, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_21807113, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_10781 : Nat.Prime 10781 :=
  lucasRow (root := 10) (factors := [(2, 2), (5, 1), (7, 2), (11, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_86249 : Nat.Prime 86249 :=
  lucasRow (root := 3) (factors := [(2, 3), (10781, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_10781, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_43986991 : Nat.Prime 43986991 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (5, 1), (17, 1), (86249, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_cons.mpr ⟨prime_86249, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_2129 : Nat.Prime 2129 :=
  lucasRow (root := 3) (factors := [(2, 4), (7, 1), (19, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_4259 : Nat.Prime 4259 :=
  lucasRow (root := 2) (factors := [(2, 1), (2129, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_2129, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_264059 : Nat.Prime 264059 :=
  lucasRow (root := 2) (factors := [(2, 1), (31, 1), (4259, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_31, List.forall_mem_cons.mpr ⟨prime_4259, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_44361913 : Nat.Prime 44361913 :=
  lucasRow (root := 11) (factors := [(2, 3), (3, 1), (7, 1), (264059, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_264059, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_2243 : Nat.Prime 2243 :=
  lucasRow (root := 2) (factors := [(2, 1), (19, 1), (59, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_cons.mpr ⟨prime_59, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_9973 : Nat.Prime 9973 :=
  lucasRow (root := 11) (factors := [(2, 2), (3, 2), (277, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_277, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_44738879 : Nat.Prime 44738879 :=
  lucasRow (root := 11) (factors := [(2, 1), (2243, 1), (9973, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_2243, List.forall_mem_cons.mpr ⟨prime_9973, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_5987 : Nat.Prime 5987 :=
  lucasRow (root := 2) (factors := [(2, 1), (41, 1), (73, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_41, List.forall_mem_cons.mpr ⟨prime_73, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_45118033 : Nat.Prime 45118033 :=
  lucasRow (root := 5) (factors := [(2, 4), (3, 1), (157, 1), (5987, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_157, List.forall_mem_cons.mpr ⟨prime_5987, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_677 : Nat.Prime 677 :=
  lucasRow (root := 2) (factors := [(2, 2), (13, 2)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_9479 : Nat.Prime 9479 :=
  lucasRow (root := 7) (factors := [(2, 1), (7, 1), (677, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_677, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_473951 : Nat.Prime 473951 :=
  lucasRow (root := 7) (factors := [(2, 1), (5, 2), (9479, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_9479, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_45499297 : Nat.Prime 45499297 :=
  lucasRow (root := 5) (factors := [(2, 5), (3, 1), (473951, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_473951, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_887 : Nat.Prime 887 :=
  lucasRow (root := 5) (factors := [(2, 1), (443, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_443, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_45882737 : Nat.Prime 45882737 :=
  lucasRow (root := 3) (factors := [(2, 4), (53, 1), (61, 1), (887, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_53, List.forall_mem_cons.mpr ⟨prime_61, List.forall_mem_cons.mpr ⟨prime_887, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_550813 : Nat.Prime 550813 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 1), (197, 1), (233, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_197, List.forall_mem_cons.mpr ⟨prime_233, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_46268293 : Nat.Prime 46268293 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 1), (7, 1), (550813, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_550813, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_13217 : Nat.Prime 13217 :=
  lucasRow (root := 3) (factors := [(2, 5), (7, 1), (59, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_59, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_46656011 : Nat.Prime 46656011 :=
  lucasRow (root := 2) (factors := [(2, 1), (5, 1), (353, 1), (13217, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_353, List.forall_mem_cons.mpr ⟨prime_13217, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_6337 : Nat.Prime 6337 :=
  lucasRow (root := 10) (factors := [(2, 6), (3, 2), (11, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_5880737 : Nat.Prime 5880737 :=
  lucasRow (root := 3) (factors := [(2, 5), (29, 1), (6337, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_29, List.forall_mem_cons.mpr ⟨prime_6337, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_47045897 : Nat.Prime 47045897 :=
  lucasRow (root := 3) (factors := [(2, 3), (5880737, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5880737, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_51563 : Nat.Prime 51563 :=
  lucasRow (root := 2) (factors := [(2, 1), (7, 1), (29, 1), (127, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_29, List.forall_mem_cons.mpr ⟨prime_127, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_47437961 : Nat.Prime 47437961 :=
  lucasRow (root := 3) (factors := [(2, 3), (5, 1), (23, 1), (51563, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_23, List.forall_mem_cons.mpr ⟨prime_51563, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_47832149 : Nat.Prime 47832149 :=
  lucasRow (root := 3) (factors := [(2, 2), (7, 1), (13, 1), (331, 1), (397, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_331, List.forall_mem_cons.mpr ⟨prime_397, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_48228553 : Nat.Prime 48228553 :=
  lucasRow (root := 10) (factors := [(2, 3), (3, 2), (61, 1), (79, 1), (139, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_61, List.forall_mem_cons.mpr ⟨prime_79, List.forall_mem_cons.mpr ⟨prime_139, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_12703 : Nat.Prime 12703 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (29, 1), (73, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_29, List.forall_mem_cons.mpr ⟨prime_73, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_838399 : Nat.Prime 838399 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (11, 1), (12703, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_12703, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_48627143 : Nat.Prime 48627143 :=
  lucasRow (root := 5) (factors := [(2, 1), (29, 1), (838399, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_29, List.forall_mem_cons.mpr ⟨prime_838399, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_2557 : Nat.Prime 2557 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 2), (71, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_71, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_599 : Nat.Prime 599 :=
  lucasRow (root := 7) (factors := [(2, 1), (13, 1), (23, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_23, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_4793 : Nat.Prime 4793 :=
  lucasRow (root := 3) (factors := [(2, 3), (599, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_599, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_9587 : Nat.Prime 9587 :=
  lucasRow (root := 2) (factors := [(2, 1), (4793, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_4793, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_49027919 : Nat.Prime 49027919 :=
  lucasRow (root := 13) (factors := [(2, 1), (2557, 1), (9587, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_2557, List.forall_mem_cons.mpr ⟨prime_9587, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_5333 : Nat.Prime 5333 :=
  lucasRow (root := 2) (factors := [(2, 2), (31, 1), (43, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_31, List.forall_mem_cons.mpr ⟨prime_43, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_10667 : Nat.Prime 10667 :=
  lucasRow (root := 2) (factors := [(2, 1), (5333, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5333, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_49430879 : Nat.Prime 49430879 :=
  lucasRow (root := 7) (factors := [(2, 1), (7, 1), (331, 1), (10667, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_331, List.forall_mem_cons.mpr ⟨prime_10667, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_2777 : Nat.Prime 2777 :=
  lucasRow (root := 3) (factors := [(2, 3), (347, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_347, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_49836043 : Nat.Prime 49836043 :=
  lucasRow (root := 14) (factors := [(2, 1), (3, 2), (997, 1), (2777, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_997, List.forall_mem_cons.mpr ⟨prime_2777, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_50243411 : Nat.Prime 50243411 :=
  lucasRow (root := 2) (factors := [(2, 1), (5, 1), (7, 1), (19, 1), (37, 1), (1021, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_cons.mpr ⟨prime_37, List.forall_mem_cons.mpr ⟨prime_1021, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_1427 : Nat.Prime 1427 :=
  lucasRow (root := 2) (factors := [(2, 1), (23, 1), (31, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_23, List.forall_mem_cons.mpr ⟨prime_31, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_248299 : Nat.Prime 248299 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (29, 1), (1427, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_29, List.forall_mem_cons.mpr ⟨prime_1427, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_8442167 : Nat.Prime 8442167 :=
  lucasRow (root := 5) (factors := [(2, 1), (17, 1), (248299, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_cons.mpr ⟨prime_248299, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_50653003 : Nat.Prime 50653003 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 1), (8442167, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_8442167, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_2741 : Nat.Prime 2741 :=
  lucasRow (root := 2) (factors := [(2, 2), (5, 1), (137, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_137, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_51064831 : Nat.Prime 51064831 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 4), (5, 1), (23, 1), (2741, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_23, List.forall_mem_cons.mpr ⟨prime_2741, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_130657 : Nat.Prime 130657 :=
  lucasRow (root := 5) (factors := [(2, 5), (3, 1), (1361, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_1361, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_51478859 : Nat.Prime 51478859 :=
  lucasRow (root := 2) (factors := [(2, 1), (197, 1), (130657, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_197, List.forall_mem_cons.mpr ⟨prime_130657, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_51895141 : Nat.Prime 51895141 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 1), (5, 1), (11, 1), (61, 1), (1289, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_61, List.forall_mem_cons.mpr ⟨prime_1289, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_1871 : Nat.Prime 1871 :=
  lucasRow (root := 14) (factors := [(2, 1), (5, 1), (11, 1), (17, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_112261 : Nat.Prime 112261 :=
  lucasRow (root := 6) (factors := [(2, 2), (3, 1), (5, 1), (1871, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_1871, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_52313627 : Nat.Prime 52313627 :=
  lucasRow (root := 2) (factors := [(2, 1), (233, 1), (112261, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_233, List.forall_mem_cons.mpr ⟨prime_112261, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_2381 : Nat.Prime 2381 :=
  lucasRow (root := 3) (factors := [(2, 2), (5, 1), (7, 1), (17, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_52734389 : Nat.Prime 52734389 :=
  lucasRow (root := 2) (factors := [(2, 2), (7, 2), (113, 1), (2381, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_113, List.forall_mem_cons.mpr ⟨prime_2381, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_11719 : Nat.Prime 11719 :=
  lucasRow (root := 6) (factors := [(2, 1), (3, 3), (7, 1), (31, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_31, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_1265653 : Nat.Prime 1265653 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 3), (11719, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_11719, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_53157427 : Nat.Prime 53157427 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 1), (7, 1), (1265653, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_1265653, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_97423 : Nat.Prime 97423 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (13, 1), (1249, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_1249, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_53582651 : Nat.Prime 53582651 :=
  lucasRow (root := 11) (factors := [(2, 1), (5, 2), (11, 1), (97423, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_97423, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_8011 : Nat.Prime 8011 :=
  lucasRow (root := 14) (factors := [(2, 1), (3, 2), (5, 1), (89, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_89, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_54010163 : Nat.Prime 54010163 :=
  lucasRow (root := 2) (factors := [(2, 1), (3371, 1), (8011, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3371, List.forall_mem_cons.mpr ⟨prime_8011, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_1183477 : Nat.Prime 1183477 :=
  lucasRow (root := 17) (factors := [(2, 2), (3, 1), (7, 1), (73, 1), (193, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_73, List.forall_mem_cons.mpr ⟨prime_193, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_54439943 : Nat.Prime 54439943 :=
  lucasRow (root := 5) (factors := [(2, 1), (23, 1), (1183477, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_23, List.forall_mem_cons.mpr ⟨prime_1183477, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_54872011 : Nat.Prime 54872011 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 2), (5, 1), (239, 1), (2551, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_239, List.forall_mem_cons.mpr ⟨prime_2551, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_1231 : Nat.Prime 1231 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (5, 1), (41, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_41, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_55306369 : Nat.Prime 55306369 :=
  lucasRow (root := 17) (factors := [(2, 7), (3, 3), (13, 1), (1231, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_1231, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_12097 : Nat.Prime 12097 :=
  lucasRow (root := 5) (factors := [(2, 6), (3, 3), (7, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_3483937 : Nat.Prime 3483937 :=
  lucasRow (root := 10) (factors := [(2, 5), (3, 2), (12097, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_12097, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_55742993 : Nat.Prime 55742993 :=
  lucasRow (root := 3) (factors := [(2, 4), (3483937, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3483937, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_21121 : Nat.Prime 21121 :=
  lucasRow (root := 19) (factors := [(2, 7), (3, 1), (5, 1), (11, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_1478471 : Nat.Prime 1478471 :=
  lucasRow (root := 7) (factors := [(2, 1), (5, 1), (7, 1), (21121, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_21121, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_56181899 : Nat.Prime 56181899 :=
  lucasRow (root := 2) (factors := [(2, 1), (19, 1), (1478471, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_cons.mpr ⟨prime_1478471, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_1179649 : Nat.Prime 1179649 :=
  lucasRow (root := 19) (factors := [(2, 17), (3, 2)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_56623153 : Nat.Prime 56623153 :=
  lucasRow (root := 10) (factors := [(2, 4), (3, 1), (1179649, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_1179649, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_49537 : Nat.Prime 49537 :=
  lucasRow (root := 10) (factors := [(2, 7), (3, 2), (43, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_43, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_3170369 : Nat.Prime 3170369 :=
  lucasRow (root := 3) (factors := [(2, 6), (49537, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_49537, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_57066643 : Nat.Prime 57066643 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 2), (3170369, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_3170369, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_4357 : Nat.Prime 4357 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 2), (11, 2)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_958541 : Nat.Prime 958541 :=
  lucasRow (root := 2) (factors := [(2, 2), (5, 1), (11, 1), (4357, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_4357, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_57512461 : Nat.Prime 57512461 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 1), (5, 1), (958541, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_958541, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_333107 : Nat.Prime 333107 :=
  lucasRow (root := 2) (factors := [(2, 1), (151, 1), (1103, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_151, List.forall_mem_cons.mpr ⟨prime_1103, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_57960619 : Nat.Prime 57960619 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (29, 1), (333107, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_29, List.forall_mem_cons.mpr ⟨prime_333107, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_58411097 : Nat.Prime 58411097 :=
  lucasRow (root := 3) (factors := [(2, 3), (73, 1), (100019, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_73, List.forall_mem_cons.mpr ⟨prime_100019, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_58863901 : Nat.Prime 58863901 :=
  lucasRow (root := 7) (factors := [(2, 2), (3, 1), (5, 2), (19, 1), (23, 1), (449, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_cons.mpr ⟨prime_23, List.forall_mem_cons.mpr ⟨prime_449, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_17623 : Nat.Prime 17623 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 2), (11, 1), (89, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_89, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_59319019 : Nat.Prime 59319019 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 2), (11, 1), (17, 1), (17623, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_cons.mpr ⟨prime_17623, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_113213 : Nat.Prime 113213 :=
  lucasRow (root := 2) (factors := [(2, 2), (11, 1), (31, 1), (83, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_31, List.forall_mem_cons.mpr ⟨prime_83, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_4981373 : Nat.Prime 4981373 :=
  lucasRow (root := 2) (factors := [(2, 2), (11, 1), (113213, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_113213, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_59776477 : Nat.Prime 59776477 :=
  lucasRow (root := 5) (factors := [(2, 2), (3, 1), (4981373, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_4981373, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_81181 : Nat.Prime 81181 :=
  lucasRow (root := 6) (factors := [(2, 2), (3, 2), (5, 1), (11, 1), (41, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_41, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_60236303 : Nat.Prime 60236303 :=
  lucasRow (root := 5) (factors := [(2, 1), (7, 1), (53, 1), (81181, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_53, List.forall_mem_cons.mpr ⟨prime_81181, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_3613 : Nat.Prime 3613 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 1), (7, 1), (43, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_43, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_867121 : Nat.Prime 867121 :=
  lucasRow (root := 7) (factors := [(2, 4), (3, 1), (5, 1), (3613, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_3613, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_60698471 : Nat.Prime 60698471 :=
  lucasRow (root := 7) (factors := [(2, 1), (5, 1), (7, 1), (867121, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_867121, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_13907 : Nat.Prime 13907 :=
  lucasRow (root := 2) (factors := [(2, 1), (17, 1), (409, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_cons.mpr ⟨prime_409, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_61162987 : Nat.Prime 61162987 :=
  lucasRow (root := 5) (factors := [(2, 1), (3, 1), (733, 1), (13907, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_733, List.forall_mem_cons.mpr ⟨prime_13907, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_7411 : Nat.Prime 7411 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 1), (5, 1), (13, 1), (19, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_61629877 : Nat.Prime 61629877 :=
  lucasRow (root := 5) (factors := [(2, 2), (3, 3), (7, 1), (11, 1), (7411, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_7411, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_2221 : Nat.Prime 2221 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 1), (5, 1), (37, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_37, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_62099161 : Nat.Prime 62099161 :=
  lucasRow (root := 7) (factors := [(2, 3), (3, 1), (5, 1), (233, 1), (2221, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_233, List.forall_mem_cons.mpr ⟨prime_2221, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_9311 : Nat.Prime 9311 :=
  lucasRow (root := 7) (factors := [(2, 1), (5, 1), (7, 2), (19, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_74489 : Nat.Prime 74489 :=
  lucasRow (root := 3) (factors := [(2, 3), (9311, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_9311, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_2234671 : Nat.Prime 2234671 :=
  lucasRow (root := 12) (factors := [(2, 1), (3, 1), (5, 1), (74489, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_74489, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_62570789 : Nat.Prime 62570789 :=
  lucasRow (root := 2) (factors := [(2, 2), (7, 1), (2234671, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_2234671, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_13267 : Nat.Prime 13267 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 2), (11, 1), (67, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_67, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_3502489 : Nat.Prime 3502489 :=
  lucasRow (root := 19) (factors := [(2, 3), (3, 1), (11, 1), (13267, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_13267, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_63044803 : Nat.Prime 63044803 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 2), (3502489, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_3502489, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_40771 : Nat.Prime 40771 :=
  lucasRow (root := 10) (factors := [(2, 1), (3, 3), (5, 1), (151, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_151, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_63521219 : Nat.Prime 63521219 :=
  lucasRow (root := 2) (factors := [(2, 1), (19, 1), (41, 1), (40771, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_cons.mpr ⟨prime_41, List.forall_mem_cons.mpr ⟨prime_40771, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_13913 : Nat.Prime 13913 :=
  lucasRow (root := 3) (factors := [(2, 3), (37, 1), (47, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_37, List.forall_mem_cons.mpr ⟨prime_47, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_278261 : Nat.Prime 278261 :=
  lucasRow (root := 2) (factors := [(2, 2), (5, 1), (13913, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_13913, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_64000031 : Nat.Prime 64000031 :=
  lucasRow (root := 7) (factors := [(2, 1), (5, 1), (23, 1), (278261, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_23, List.forall_mem_cons.mpr ⟨prime_278261, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_64481251 : Nat.Prime 64481251 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (5, 5), (19, 1), (181, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_cons.mpr ⟨prime_181, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_64964831 : Nat.Prime 64964831 :=
  lucasRow (root := 17) (factors := [(2, 1), (5, 1), (7, 1), (43, 1), (113, 1), (191, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_43, List.forall_mem_cons.mpr ⟨prime_113, List.forall_mem_cons.mpr ⟨prime_191, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_1399 : Nat.Prime 1399 :=
  lucasRow (root := 13) (factors := [(2, 1), (3, 1), (233, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_233, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_2045339 : Nat.Prime 2045339 :=
  lucasRow (root := 2) (factors := [(2, 1), (17, 1), (43, 1), (1399, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_cons.mpr ⟨prime_43, List.forall_mem_cons.mpr ⟨prime_1399, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_65450849 : Nat.Prime 65450849 :=
  lucasRow (root := 3) (factors := [(2, 5), (2045339, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_2045339, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_2137 : Nat.Prime 2137 :=
  lucasRow (root := 10) (factors := [(2, 3), (3, 1), (89, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_89, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_65939273 : Nat.Prime 65939273 :=
  lucasRow (root := 6) (factors := [(2, 3), (7, 1), (19, 1), (29, 1), (2137, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_cons.mpr ⟨prime_29, List.forall_mem_cons.mpr ⟨prime_2137, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_132331 : Nat.Prime 132331 :=
  lucasRow (root := 11) (factors := [(2, 1), (3, 1), (5, 1), (11, 1), (401, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_401, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_66430163 : Nat.Prime 66430163 :=
  lucasRow (root := 2) (factors := [(2, 1), (251, 1), (132331, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_251, List.forall_mem_cons.mpr ⟨prime_132331, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_66923447 : Nat.Prime 66923447 :=
  lucasRow (root := 5) (factors := [(2, 1), (131, 1), (179, 1), (1427, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_131, List.forall_mem_cons.mpr ⟨prime_179, List.forall_mem_cons.mpr ⟨prime_1427, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_732817 : Nat.Prime 732817 :=
  lucasRow (root := 5) (factors := [(2, 4), (3, 2), (7, 1), (727, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_727, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_33709583 : Nat.Prime 33709583 :=
  lucasRow (root := 5) (factors := [(2, 1), (23, 1), (732817, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_23, List.forall_mem_cons.mpr ⟨prime_732817, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_67419167 : Nat.Prime 67419167 :=
  lucasRow (root := 5) (factors := [(2, 1), (33709583, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_33709583, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_58049 : Nat.Prime 58049 :=
  lucasRow (root := 3) (factors := [(2, 6), (907, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_907, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_67917331 : Nat.Prime 67917331 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 2), (5, 1), (13, 1), (58049, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_58049, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_10657 : Nat.Prime 10657 :=
  lucasRow (root := 7) (factors := [(2, 5), (3, 2), (37, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_37, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_68417941 : Nat.Prime 68417941 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 1), (5, 1), (107, 1), (10657, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_107, List.forall_mem_cons.mpr ⟨prime_10657, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_2003 : Nat.Prime 2003 :=
  lucasRow (root := 5) (factors := [(2, 1), (7, 1), (11, 1), (13, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_4007 : Nat.Prime 4007 :=
  lucasRow (root := 5) (factors := [(2, 1), (2003, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_2003, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_200351 : Nat.Prime 200351 :=
  lucasRow (root := 7) (factors := [(2, 1), (5, 2), (4007, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_4007, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_400703 : Nat.Prime 400703 :=
  lucasRow (root := 5) (factors := [(2, 1), (200351, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_200351, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_801407 : Nat.Prime 801407 :=
  lucasRow (root := 5) (factors := [(2, 1), (400703, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_400703, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_68921003 : Nat.Prime 68921003 :=
  lucasRow (root := 2) (factors := [(2, 1), (43, 1), (801407, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_43, List.forall_mem_cons.mpr ⟨prime_801407, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_1481 : Nat.Prime 1481 :=
  lucasRow (root := 3) (factors := [(2, 3), (5, 1), (37, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_37, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_8887 : Nat.Prime 8887 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (1481, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_1481, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_53323 : Nat.Prime 53323 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 1), (8887, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_8887, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_69426547 : Nat.Prime 69426547 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (7, 1), (31, 1), (53323, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_31, List.forall_mem_cons.mpr ⟨prime_53323, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_2011 : Nat.Prime 2011 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (5, 1), (67, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_67, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_69934537 : Nat.Prime 69934537 :=
  lucasRow (root := 5) (factors := [(2, 3), (3, 3), (7, 1), (23, 1), (2011, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_23, List.forall_mem_cons.mpr ⟨prime_2011, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_937 : Nat.Prime 937 :=
  lucasRow (root := 5) (factors := [(2, 3), (3, 2), (13, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_5623 : Nat.Prime 5623 :=
  lucasRow (root := 5) (factors := [(2, 1), (3, 1), (937, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_937, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_978403 : Nat.Prime 978403 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 1), (29, 1), (5623, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_29, List.forall_mem_cons.mpr ⟨prime_5623, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_70445017 : Nat.Prime 70445017 :=
  lucasRow (root := 5) (factors := [(2, 3), (3, 2), (978403, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_978403, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_1773949 : Nat.Prime 1773949 :=
  lucasRow (root := 6) (factors := [(2, 2), (3, 1), (11, 1), (89, 1), (151, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_89, List.forall_mem_cons.mpr ⟨prime_151, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_70957961 : Nat.Prime 70957961 :=
  lucasRow (root := 3) (factors := [(2, 3), (5, 1), (1773949, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_1773949, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_1741 : Nat.Prime 1741 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 1), (5, 1), (29, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_29, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_38303 : Nat.Prime 38303 :=
  lucasRow (root := 5) (factors := [(2, 1), (11, 1), (1741, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_1741, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_71473399 : Nat.Prime 71473399 :=
  lucasRow (root := 6) (factors := [(2, 1), (3, 1), (311, 1), (38303, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_311, List.forall_mem_cons.mpr ⟨prime_38303, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_71991329 : Nat.Prime 71991329 :=
  lucasRow (root := 3) (factors := [(2, 5), (17, 1), (59, 1), (2243, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_cons.mpr ⟨prime_59, List.forall_mem_cons.mpr ⟨prime_2243, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_4028429 : Nat.Prime 4028429 :=
  lucasRow (root := 2) (factors := [(2, 2), (449, 1), (2243, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_449, List.forall_mem_cons.mpr ⟨prime_2243, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_72511723 : Nat.Prime 72511723 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 2), (4028429, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_4028429, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_43891 : Nat.Prime 43891 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (5, 1), (7, 1), (11, 1), (19, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_2282333 : Nat.Prime 2282333 :=
  lucasRow (root := 2) (factors := [(2, 2), (13, 1), (43891, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_43891, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_73034657 : Nat.Prime 73034657 :=
  lucasRow (root := 3) (factors := [(2, 5), (2282333, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_2282333, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_73560061 : Nat.Prime 73560061 :=
  lucasRow (root := 6) (factors := [(2, 2), (3, 2), (5, 1), (7, 1), (79, 1), (739, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_79, List.forall_mem_cons.mpr ⟨prime_739, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_6174001 : Nat.Prime 6174001 :=
  lucasRow (root := 38) (factors := [(2, 4), (3, 2), (5, 3), (7, 3)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_74088013 : Nat.Prime 74088013 :=
  lucasRow (root := 5) (factors := [(2, 2), (3, 1), (6174001, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_6174001, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_3719 : Nat.Prime 3719 :=
  lucasRow (root := 7) (factors := [(2, 1), (11, 1), (13, 2)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_163637 : Nat.Prime 163637 :=
  lucasRow (root := 2) (factors := [(2, 2), (11, 1), (3719, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_3719, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_74618473 : Nat.Prime 74618473 :=
  lucasRow (root := 37) (factors := [(2, 3), (3, 1), (19, 1), (163637, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_cons.mpr ⟨prime_163637, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_607 : Nat.Prime 607 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (101, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_101, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_75151457 : Nat.Prime 75151457 :=
  lucasRow (root := 3) (factors := [(2, 5), (53, 1), (73, 1), (607, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_53, List.forall_mem_cons.mpr ⟨prime_73, List.forall_mem_cons.mpr ⟨prime_607, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_541 : Nat.Prime 541 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 3), (5, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_3331 : Nat.Prime 3331 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 2), (5, 1), (37, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_37, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_75686983 : Nat.Prime 75686983 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (7, 1), (541, 1), (3331, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_541, List.forall_mem_cons.mpr ⟨prime_3331, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_3547 : Nat.Prime 3547 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 2), (197, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_197, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_76225031 : Nat.Prime 76225031 :=
  lucasRow (root := 7) (factors := [(2, 1), (5, 1), (7, 1), (307, 1), (3547, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_307, List.forall_mem_cons.mpr ⟨prime_3547, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_8581 : Nat.Prime 8581 :=
  lucasRow (root := 6) (factors := [(2, 2), (3, 1), (5, 1), (11, 1), (13, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_76765627 : Nat.Prime 76765627 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 2), (7, 1), (71, 1), (8581, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_71, List.forall_mem_cons.mpr ⟨prime_8581, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_144773 : Nat.Prime 144773 :=
  lucasRow (root := 2) (factors := [(2, 2), (17, 1), (2129, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_cons.mpr ⟨prime_2129, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_77308783 : Nat.Prime 77308783 :=
  lucasRow (root := 6) (factors := [(2, 1), (3, 1), (89, 1), (144773, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_89, List.forall_mem_cons.mpr ⟨prime_144773, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_13313 : Nat.Prime 13313 :=
  lucasRow (root := 3) (factors := [(2, 10), (13, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_1144919 : Nat.Prime 1144919 :=
  lucasRow (root := 17) (factors := [(2, 1), (43, 1), (13313, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_43, List.forall_mem_cons.mpr ⟨prime_13313, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_77854493 : Nat.Prime 77854493 :=
  lucasRow (root := 5) (factors := [(2, 2), (17, 1), (1144919, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_cons.mpr ⟨prime_1144919, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_577 : Nat.Prime 577 :=
  lucasRow (root := 5) (factors := [(2, 6), (3, 2)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_78402761 : Nat.Prime 78402761 :=
  lucasRow (root := 3) (factors := [(2, 3), (5, 1), (43, 1), (79, 1), (577, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_43, List.forall_mem_cons.mpr ⟨prime_79, List.forall_mem_cons.mpr ⟨prime_577, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_1033 : Nat.Prime 1033 :=
  lucasRow (root := 5) (factors := [(2, 3), (3, 1), (43, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_43, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_22727 : Nat.Prime 22727 :=
  lucasRow (root := 5) (factors := [(2, 1), (11, 1), (1033, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_1033, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_78953599 : Nat.Prime 78953599 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 2), (193, 1), (22727, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_193, List.forall_mem_cons.mpr ⟨prime_22727, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_6679 : Nat.Prime 6679 :=
  lucasRow (root := 7) (factors := [(2, 1), (3, 2), (7, 1), (53, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_53, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_427457 : Nat.Prime 427457 :=
  lucasRow (root := 3) (factors := [(2, 6), (6679, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_6679, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_79507003 : Nat.Prime 79507003 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 1), (31, 1), (427457, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_31, List.forall_mem_cons.mpr ⟨prime_427457, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_379 : Nat.Prime 379 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 3), (7, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_80062993 : Nat.Prime 80062993 :=
  lucasRow (root := 5) (factors := [(2, 4), (3, 4), (163, 1), (379, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_163, List.forall_mem_cons.mpr ⟨prime_379, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_1597 : Nat.Prime 1597 :=
  lucasRow (root := 11) (factors := [(2, 2), (3, 1), (7, 1), (19, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_15971 : Nat.Prime 15971 :=
  lucasRow (root := 2) (factors := [(2, 1), (5, 1), (1597, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_1597, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_80621609 : Nat.Prime 80621609 :=
  lucasRow (root := 3) (factors := [(2, 3), (631, 1), (15971, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_631, List.forall_mem_cons.mpr ⟨prime_15971, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_20563 : Nat.Prime 20563 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (23, 1), (149, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_23, List.forall_mem_cons.mpr ⟨prime_149, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_1932923 : Nat.Prime 1932923 :=
  lucasRow (root := 2) (factors := [(2, 1), (47, 1), (20563, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_47, List.forall_mem_cons.mpr ⟨prime_20563, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_81182767 : Nat.Prime 81182767 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (7, 1), (1932923, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_1932923, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_40751 : Nat.Prime 40751 :=
  lucasRow (root := 14) (factors := [(2, 1), (5, 3), (163, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_163, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_81746507 : Nat.Prime 81746507 :=
  lucasRow (root := 2) (factors := [(2, 1), (17, 1), (59, 1), (40751, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_cons.mpr ⟨prime_59, List.forall_mem_cons.mpr ⟨prime_40751, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_188791 : Nat.Prime 188791 :=
  lucasRow (root := 7) (factors := [(2, 1), (3, 1), (5, 1), (7, 1), (29, 1), (31, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_29, List.forall_mem_cons.mpr ⟨prime_31, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_82312877 : Nat.Prime 82312877 :=
  lucasRow (root := 2) (factors := [(2, 2), (109, 1), (188791, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_109, List.forall_mem_cons.mpr ⟨prime_188791, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_2153 : Nat.Prime 2153 :=
  lucasRow (root := 3) (factors := [(2, 3), (269, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_269, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_82881889 : Nat.Prime 82881889 :=
  lucasRow (root := 7) (factors := [(2, 5), (3, 1), (401, 1), (2153, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_401, List.forall_mem_cons.mpr ⟨prime_2153, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_18253 : Nat.Prime 18253 :=
  lucasRow (root := 5) (factors := [(2, 2), (3, 3), (13, 2)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_109519 : Nat.Prime 109519 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (18253, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_18253, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_83453479 : Nat.Prime 83453479 :=
  lucasRow (root := 6) (factors := [(2, 1), (3, 1), (127, 1), (109519, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_127, List.forall_mem_cons.mpr ⟨prime_109519, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_457 : Nat.Prime 457 :=
  lucasRow (root := 13) (factors := [(2, 3), (3, 1), (19, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_1069 : Nat.Prime 1069 :=
  lucasRow (root := 6) (factors := [(2, 2), (3, 1), (89, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_89, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_84027677 : Nat.Prime 84027677 :=
  lucasRow (root := 2) (factors := [(2, 2), (43, 1), (457, 1), (1069, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_43, List.forall_mem_cons.mpr ⟨prime_457, List.forall_mem_cons.mpr ⟨prime_1069, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_22171 : Nat.Prime 22171 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 1), (5, 1), (739, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_739, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_84604537 : Nat.Prime 84604537 :=
  lucasRow (root := 5) (factors := [(2, 3), (3, 2), (53, 1), (22171, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_53, List.forall_mem_cons.mpr ⟨prime_22171, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_13049 : Nat.Prime 13049 :=
  lucasRow (root := 3) (factors := [(2, 3), (7, 1), (233, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_233, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_887333 : Nat.Prime 887333 :=
  lucasRow (root := 2) (factors := [(2, 2), (17, 1), (13049, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_cons.mpr ⟨prime_13049, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_1774667 : Nat.Prime 1774667 :=
  lucasRow (root := 2) (factors := [(2, 1), (887333, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_887333, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_85184017 : Nat.Prime 85184017 :=
  lucasRow (root := 5) (factors := [(2, 4), (3, 1), (1774667, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_1774667, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_20939 : Nat.Prime 20939 :=
  lucasRow (root := 2) (factors := [(2, 1), (19, 2), (29, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_cons.mpr ⟨prime_29, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_42883073 : Nat.Prime 42883073 :=
  lucasRow (root := 3) (factors := [(2, 11), (20939, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_20939, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_85766147 : Nat.Prime 85766147 :=
  lucasRow (root := 2) (factors := [(2, 1), (42883073, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_42883073, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_17551 : Nat.Prime 17551 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 3), (5, 2), (13, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_86350921 : Nat.Prime 86350921 :=
  lucasRow (root := 11) (factors := [(2, 3), (3, 1), (5, 1), (41, 1), (17551, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_41, List.forall_mem_cons.mpr ⟨prime_17551, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_86938333 : Nat.Prime 86938333 :=
  lucasRow (root := 19) (factors := [(2, 2), (3, 1), (13, 2), (163, 1), (263, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_163, List.forall_mem_cons.mpr ⟨prime_263, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_5393 : Nat.Prime 5393 :=
  lucasRow (root := 3) (factors := [(2, 4), (337, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_337, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_87528391 : Nat.Prime 87528391 :=
  lucasRow (root := 12) (factors := [(2, 1), (3, 1), (5, 1), (541, 1), (5393, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_541, List.forall_mem_cons.mpr ⟨prime_5393, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_1109 : Nat.Prime 1109 :=
  lucasRow (root := 2) (factors := [(2, 2), (277, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_277, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_88121141 : Nat.Prime 88121141 :=
  lucasRow (root := 3) (factors := [(2, 2), (5, 1), (29, 1), (137, 1), (1109, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_29, List.forall_mem_cons.mpr ⟨prime_137, List.forall_mem_cons.mpr ⟨prime_1109, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_8893 : Nat.Prime 8893 :=
  lucasRow (root := 5) (factors := [(2, 2), (3, 2), (13, 1), (19, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_88716569 : Nat.Prime 88716569 :=
  lucasRow (root := 3) (factors := [(2, 3), (29, 1), (43, 1), (8893, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_29, List.forall_mem_cons.mpr ⟨prime_43, List.forall_mem_cons.mpr ⟨prime_8893, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_112771 : Nat.Prime 112771 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 2), (5, 1), (7, 1), (179, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_179, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_22328659 : Nat.Prime 22328659 :=
  lucasRow (root := 11) (factors := [(2, 1), (3, 2), (11, 1), (112771, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_112771, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_89314637 : Nat.Prime 89314637 :=
  lucasRow (root := 2) (factors := [(2, 2), (22328659, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_22328659, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_14779 : Nat.Prime 14779 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 2), (821, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_821, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_89915437 : Nat.Prime 89915437 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 2), (13, 2), (14779, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_14779, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_90518861 : Nat.Prime 90518861 :=
  lucasRow (root := 3) (factors := [(2, 2), (5, 1), (29, 1), (239, 1), (653, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_29, List.forall_mem_cons.mpr ⟨prime_239, List.forall_mem_cons.mpr ⟨prime_653, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_1627 : Nat.Prime 1627 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (271, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_271, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_7001 : Nat.Prime 7001 :=
  lucasRow (root := 3) (factors := [(2, 3), (5, 3), (7, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_91125017 : Nat.Prime 91125017 :=
  lucasRow (root := 3) (factors := [(2, 3), (1627, 1), (7001, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_1627, List.forall_mem_cons.mpr ⟨prime_7001, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_44531 : Nat.Prime 44531 :=
  lucasRow (root := 2) (factors := [(2, 1), (5, 1), (61, 1), (73, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_61, List.forall_mem_cons.mpr ⟨prime_73, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_91733861 : Nat.Prime 91733861 :=
  lucasRow (root := 2) (factors := [(2, 2), (5, 1), (103, 1), (44531, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_103, List.forall_mem_cons.mpr ⟨prime_44531, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_211 : Nat.Prime 211 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 1), (5, 1), (7, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_92345417 : Nat.Prime 92345417 :=
  lucasRow (root := 3) (factors := [(2, 3), (211, 1), (227, 1), (241, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_211, List.forall_mem_cons.mpr ⟨prime_227, List.forall_mem_cons.mpr ⟨prime_241, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_77081 : Nat.Prime 77081 :=
  lucasRow (root := 3) (factors := [(2, 3), (5, 1), (41, 1), (47, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_41, List.forall_mem_cons.mpr ⟨prime_47, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_92959687 : Nat.Prime 92959687 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 2), (67, 1), (77081, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_67, List.forall_mem_cons.mpr ⟨prime_77081, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_1559611 : Nat.Prime 1559611 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 2), (5, 1), (13, 1), (31, 1), (43, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_31, List.forall_mem_cons.mpr ⟨prime_43, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_15596111 : Nat.Prime 15596111 :=
  lucasRow (root := 13) (factors := [(2, 1), (5, 1), (1559611, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_1559611, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_93576667 : Nat.Prime 93576667 :=
  lucasRow (root := 13) (factors := [(2, 1), (3, 1), (15596111, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_15596111, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_2711 : Nat.Prime 2711 :=
  lucasRow (root := 7) (factors := [(2, 1), (5, 1), (271, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_271, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_5791 : Nat.Prime 5791 :=
  lucasRow (root := 6) (factors := [(2, 1), (3, 1), (5, 1), (193, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_193, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_94196407 : Nat.Prime 94196407 :=
  lucasRow (root := 5) (factors := [(2, 1), (3, 1), (2711, 1), (5791, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_2711, List.forall_mem_cons.mpr ⟨prime_5791, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_1283 : Nat.Prime 1283 :=
  lucasRow (root := 2) (factors := [(2, 1), (641, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_641, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_94818833 : Nat.Prime 94818833 :=
  lucasRow (root := 3) (factors := [(2, 4), (31, 1), (149, 1), (1283, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_31, List.forall_mem_cons.mpr ⟨prime_149, List.forall_mem_cons.mpr ⟨prime_1283, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_47722001 : Nat.Prime 47722001 :=
  lucasRow (root := 3) (factors := [(2, 4), (5, 3), (107, 1), (223, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_107, List.forall_mem_cons.mpr ⟨prime_223, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_95444003 : Nat.Prime 95444003 :=
  lucasRow (root := 2) (factors := [(2, 1), (47722001, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_47722001, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_4002997 : Nat.Prime 4002997 :=
  lucasRow (root := 5) (factors := [(2, 2), (3, 1), (19, 1), (97, 1), (181, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_cons.mpr ⟨prime_97, List.forall_mem_cons.mpr ⟨prime_181, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_96071929 : Nat.Prime 96071929 :=
  lucasRow (root := 13) (factors := [(2, 3), (3, 1), (4002997, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_4002997, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_3931 : Nat.Prime 3931 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 1), (5, 1), (131, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_131, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_96702601 : Nat.Prime 96702601 :=
  lucasRow (root := 13) (factors := [(2, 3), (3, 1), (5, 2), (41, 1), (3931, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_41, List.forall_mem_cons.mpr ⟨prime_3931, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_991 : Nat.Prime 991 :=
  lucasRow (root := 6) (factors := [(2, 1), (3, 2), (5, 1), (11, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_1637 : Nat.Prime 1637 :=
  lucasRow (root := 2) (factors := [(2, 2), (409, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_409, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_97336021 : Nat.Prime 97336021 :=
  lucasRow (root := 7) (factors := [(2, 2), (3, 1), (5, 1), (991, 1), (1637, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_991, List.forall_mem_cons.mpr ⟨prime_1637, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_5099 : Nat.Prime 5099 :=
  lucasRow (root := 2) (factors := [(2, 1), (2549, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_2549, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_97972187 : Nat.Prime 97972187 :=
  lucasRow (root := 2) (factors := [(2, 1), (13, 1), (739, 1), (5099, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_739, List.forall_mem_cons.mpr ⟨prime_5099, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_5478397 : Nat.Prime 5478397 :=
  lucasRow (root := 15) (factors := [(2, 2), (3, 1), (7, 3), (11, 3)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_98611147 : Nat.Prime 98611147 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 2), (5478397, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5478397, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_3847 : Nat.Prime 3847 :=
  lucasRow (root := 5) (factors := [(2, 1), (3, 1), (641, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_641, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_384701 : Nat.Prime 384701 :=
  lucasRow (root := 2) (factors := [(2, 2), (5, 2), (3847, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_3847, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_99252859 : Nat.Prime 99252859 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 1), (43, 1), (384701, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_43, List.forall_mem_cons.mpr ⟨prime_384701, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_53593 : Nat.Prime 53593 :=
  lucasRow (root := 5) (factors := [(2, 3), (3, 1), (7, 1), (11, 1), (29, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_29, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_99897353 : Nat.Prime 99897353 :=
  lucasRow (root := 3) (factors := [(2, 3), (233, 1), (53593, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_233, List.forall_mem_cons.mpr ⟨prime_53593, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_2293 : Nat.Prime 2293 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 1), (191, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_191, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_82549 : Nat.Prime 82549 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 2), (2293, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_2293, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_100544683 : Nat.Prime 100544683 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 1), (7, 1), (29, 1), (82549, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_29, List.forall_mem_cons.mpr ⟨prime_82549, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_101194699 : Nat.Prime 101194699 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 1), (11, 1), (433, 1), (3541, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_433, List.forall_mem_cons.mpr ⟨prime_3541, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_101847601 : Nat.Prime 101847601 :=
  lucasRow (root := 37) (factors := [(2, 4), (3, 2), (5, 2), (19, 1), (1489, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_cons.mpr ⟨prime_1489, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_175519 : Nat.Prime 175519 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 2), (7, 2), (199, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_199, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_702077 : Nat.Prime 702077 :=
  lucasRow (root := 2) (factors := [(2, 2), (175519, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_175519, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_102503243 : Nat.Prime 102503243 :=
  lucasRow (root := 2) (factors := [(2, 1), (73, 1), (702077, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_73, List.forall_mem_cons.mpr ⟨prime_702077, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_103161713 : Nat.Prime 103161713 :=
  lucasRow (root := 3) (factors := [(2, 4), (17, 1), (347, 1), (1093, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_cons.mpr ⟨prime_347, List.forall_mem_cons.mpr ⟨prime_1093, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_1777 : Nat.Prime 1777 :=
  lucasRow (root := 5) (factors := [(2, 4), (3, 1), (37, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_37, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_103823003 : Nat.Prime 103823003 :=
  lucasRow (root := 2) (factors := [(2, 1), (131, 1), (223, 1), (1777, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_131, List.forall_mem_cons.mpr ⟨prime_223, List.forall_mem_cons.mpr ⟨prime_1777, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_27893 : Nat.Prime 27893 :=
  lucasRow (root := 2) (factors := [(2, 2), (19, 1), (367, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_cons.mpr ⟨prime_367, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_104487179 : Nat.Prime 104487179 :=
  lucasRow (root := 2) (factors := [(2, 1), (1873, 1), (27893, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_1873, List.forall_mem_cons.mpr ⟨prime_27893, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_105154051 : Nat.Prime 105154051 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 1), (5, 2), (433, 1), (1619, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_433, List.forall_mem_cons.mpr ⟨prime_1619, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_74419 : Nat.Prime 74419 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 1), (79, 1), (157, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_79, List.forall_mem_cons.mpr ⟨prime_157, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_105823819 : Nat.Prime 105823819 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 2), (79, 1), (74419, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_79, List.forall_mem_cons.mpr ⟨prime_74419, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_1621 : Nat.Prime 1621 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 4), (5, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_106496459 : Nat.Prime 106496459 :=
  lucasRow (root := 2) (factors := [(2, 1), (107, 1), (307, 1), (1621, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_107, List.forall_mem_cons.mpr ⟨prime_307, List.forall_mem_cons.mpr ⟨prime_1621, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_136351 : Nat.Prime 136351 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 3), (5, 2), (101, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_101, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_107171887 : Nat.Prime 107171887 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (131, 1), (136351, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_131, List.forall_mem_cons.mpr ⟨prime_136351, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_5991677 : Nat.Prime 5991677 :=
  lucasRow (root := 2) (factors := [(2, 2), (67, 1), (79, 1), (283, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_67, List.forall_mem_cons.mpr ⟨prime_79, List.forall_mem_cons.mpr ⟨prime_283, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_107850187 : Nat.Prime 107850187 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 2), (5991677, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5991677, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_262153 : Nat.Prime 262153 :=
  lucasRow (root := 10) (factors := [(2, 3), (3, 2), (11, 1), (331, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_331, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_108531343 : Nat.Prime 108531343 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 2), (23, 1), (262153, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_23, List.forall_mem_cons.mpr ⟨prime_262153, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_3019 : Nat.Prime 3019 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 1), (503, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_503, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_2874089 : Nat.Prime 2874089 :=
  lucasRow (root := 3) (factors := [(2, 3), (7, 1), (17, 1), (3019, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_cons.mpr ⟨prime_3019, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_109215383 : Nat.Prime 109215383 :=
  lucasRow (root := 5) (factors := [(2, 1), (19, 1), (2874089, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_cons.mpr ⟨prime_2874089, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_10903 : Nat.Prime 10903 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (23, 1), (79, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_23, List.forall_mem_cons.mpr ⟨prime_79, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_9158521 : Nat.Prime 9158521 :=
  lucasRow (root := 19) (factors := [(2, 3), (3, 1), (5, 1), (7, 1), (10903, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_10903, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_109902253 : Nat.Prime 109902253 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 1), (9158521, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_9158521, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_1583 : Nat.Prime 1583 :=
  lucasRow (root := 5) (factors := [(2, 1), (7, 1), (113, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_113, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_3167 : Nat.Prime 3167 :=
  lucasRow (root := 5) (factors := [(2, 1), (1583, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_1583, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_285031 : Nat.Prime 285031 :=
  lucasRow (root := 6) (factors := [(2, 1), (3, 2), (5, 1), (3167, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_3167, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_110592029 : Nat.Prime 110592029 :=
  lucasRow (root := 2) (factors := [(2, 2), (97, 1), (285031, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_97, List.forall_mem_cons.mpr ⟨prime_285031, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_214009 : Nat.Prime 214009 :=
  lucasRow (root := 19) (factors := [(2, 3), (3, 1), (37, 1), (241, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_37, List.forall_mem_cons.mpr ⟨prime_241, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_111284681 : Nat.Prime 111284681 :=
  lucasRow (root := 3) (factors := [(2, 3), (5, 1), (13, 1), (214009, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_214009, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_8263 : Nat.Prime 8263 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 5), (17, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_111980177 : Nat.Prime 111980177 :=
  lucasRow (root := 5) (factors := [(2, 4), (7, 1), (11, 2), (8263, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_8263, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_12253 : Nat.Prime 12253 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 1), (1021, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_1021, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_112678589 : Nat.Prime 112678589 :=
  lucasRow (root := 2) (factors := [(2, 2), (11, 2), (19, 1), (12253, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_cons.mpr ⟨prime_12253, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_617 : Nat.Prime 617 :=
  lucasRow (root := 3) (factors := [(2, 3), (7, 1), (11, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_2297 : Nat.Prime 2297 :=
  lucasRow (root := 5) (factors := [(2, 3), (7, 1), (41, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_41, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_5668997 : Nat.Prime 5668997 :=
  lucasRow (root := 2) (factors := [(2, 2), (617, 1), (2297, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_617, List.forall_mem_cons.mpr ⟨prime_2297, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_113379941 : Nat.Prime 113379941 :=
  lucasRow (root := 2) (factors := [(2, 2), (5, 1), (5668997, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_5668997, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_21221 : Nat.Prime 21221 :=
  lucasRow (root := 2) (factors := [(2, 2), (5, 1), (1061, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_1061, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_1188377 : Nat.Prime 1188377 :=
  lucasRow (root := 3) (factors := [(2, 3), (7, 1), (21221, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_21221, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_114084193 : Nat.Prime 114084193 :=
  lucasRow (root := 5) (factors := [(2, 5), (3, 1), (1188377, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_1188377, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_19131877 : Nat.Prime 19131877 :=
  lucasRow (root := 5) (factors := [(2, 2), (3, 14)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_114791263 : Nat.Prime 114791263 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (19131877, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_19131877, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_859 : Nat.Prime 859 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 1), (11, 1), (13, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_695791 : Nat.Prime 695791 :=
  lucasRow (root := 6) (factors := [(2, 1), (3, 4), (5, 1), (859, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_859, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_115501307 : Nat.Prime 115501307 :=
  lucasRow (root := 2) (factors := [(2, 1), (83, 1), (695791, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_83, List.forall_mem_cons.mpr ⟨prime_695791, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_2917 : Nat.Prime 2917 :=
  lucasRow (root := 5) (factors := [(2, 2), (3, 6)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_116681 : Nat.Prime 116681 :=
  lucasRow (root := 3) (factors := [(2, 3), (5, 1), (2917, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_2917, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_116214277 : Nat.Prime 116214277 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 1), (83, 1), (116681, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_83, List.forall_mem_cons.mpr ⟨prime_116681, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_8053 : Nat.Prime 8053 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 1), (11, 1), (61, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_61, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_177167 : Nat.Prime 177167 :=
  lucasRow (root := 5) (factors := [(2, 1), (11, 1), (8053, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_8053, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_116930221 : Nat.Prime 116930221 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 1), (5, 1), (11, 1), (177167, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_177167, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_379513 : Nat.Prime 379513 :=
  lucasRow (root := 5) (factors := [(2, 3), (3, 3), (7, 1), (251, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_251, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_117649031 : Nat.Prime 117649031 :=
  lucasRow (root := 11) (factors := [(2, 1), (5, 1), (31, 1), (379513, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_31, List.forall_mem_cons.mpr ⟨prime_379513, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_118370773 : Nat.Prime 118370773 :=
  lucasRow (root := 5) (factors := [(2, 2), (3, 2), (13, 1), (31, 1), (41, 1), (199, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_31, List.forall_mem_cons.mpr ⟨prime_41, List.forall_mem_cons.mpr ⟨prime_199, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_60271 : Nat.Prime 60271 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (5, 1), (7, 2), (41, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_41, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_59547749 : Nat.Prime 59547749 :=
  lucasRow (root := 2) (factors := [(2, 2), (13, 1), (19, 1), (60271, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_cons.mpr ⟨prime_60271, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_119095499 : Nat.Prime 119095499 :=
  lucasRow (root := 2) (factors := [(2, 1), (59547749, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_59547749, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_1031 : Nat.Prime 1031 :=
  lucasRow (root := 14) (factors := [(2, 1), (5, 1), (103, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_103, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_2063 : Nat.Prime 2063 :=
  lucasRow (root := 5) (factors := [(2, 1), (1031, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_1031, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_119823167 : Nat.Prime 119823167 :=
  lucasRow (root := 5) (factors := [(2, 1), (113, 1), (257, 1), (2063, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_113, List.forall_mem_cons.mpr ⟨prime_257, List.forall_mem_cons.mpr ⟨prime_2063, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_10046149 : Nat.Prime 10046149 :=
  lucasRow (root := 10) (factors := [(2, 2), (3, 1), (7, 1), (41, 1), (2917, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_41, List.forall_mem_cons.mpr ⟨prime_2917, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_120553789 : Nat.Prime 120553789 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 1), (10046149, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_10046149, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_121287377 : Nat.Prime 121287377 :=
  lucasRow (root := 6) (factors := [(2, 4), (7, 1), (31, 1), (181, 1), (193, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_31, List.forall_mem_cons.mpr ⟨prime_181, List.forall_mem_cons.mpr ⟨prime_193, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_122023939 : Nat.Prime 122023939 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 1), (29, 1), (43, 1), (47, 1), (347, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_29, List.forall_mem_cons.mpr ⟨prime_43, List.forall_mem_cons.mpr ⟨prime_47, List.forall_mem_cons.mpr ⟨prime_347, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_4973 : Nat.Prime 4973 :=
  lucasRow (root := 2) (factors := [(2, 2), (11, 1), (113, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_113, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_12343 : Nat.Prime 12343 :=
  lucasRow (root := 7) (factors := [(2, 1), (3, 1), (11, 2), (17, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_122763479 : Nat.Prime 122763479 :=
  lucasRow (root := 11) (factors := [(2, 1), (4973, 1), (12343, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_4973, List.forall_mem_cons.mpr ⟨prime_12343, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_30876499 : Nat.Prime 30876499 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 3), (83, 3)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_83, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_123505997 : Nat.Prime 123505997 :=
  lucasRow (root := 2) (factors := [(2, 2), (30876499, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_30876499, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_31062877 : Nat.Prime 31062877 :=
  lucasRow (root := 7) (factors := [(2, 2), (3, 1), (13, 2), (17, 2), (53, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_cons.mpr ⟨prime_53, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_124251509 : Nat.Prime 124251509 :=
  lucasRow (root := 2) (factors := [(2, 2), (31062877, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_31062877, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_62500001 : Nat.Prime 62500001 :=
  lucasRow (root := 6) (factors := [(2, 5), (5, 9)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_125000003 : Nat.Prime 125000003 :=
  lucasRow (root := 2) (factors := [(2, 1), (62500001, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_62500001, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_250501 : Nat.Prime 250501 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 1), (5, 3), (167, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_167, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_125751503 : Nat.Prime 125751503 :=
  lucasRow (root := 5) (factors := [(2, 1), (251, 1), (250501, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_251, List.forall_mem_cons.mpr ⟨prime_250501, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_248051 : Nat.Prime 248051 :=
  lucasRow (root := 6) (factors := [(2, 1), (5, 2), (11, 2), (41, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_41, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_126506011 : Nat.Prime 126506011 :=
  lucasRow (root := 10) (factors := [(2, 1), (3, 1), (5, 1), (17, 1), (248051, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_cons.mpr ⟨prime_248051, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_1153 : Nat.Prime 1153 :=
  lucasRow (root := 5) (factors := [(2, 7), (3, 2)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_127263529 : Nat.Prime 127263529 :=
  lucasRow (root := 22) (factors := [(2, 3), (3, 3), (7, 1), (73, 1), (1153, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_73, List.forall_mem_cons.mpr ⟨prime_1153, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_10193 : Nat.Prime 10193 :=
  lucasRow (root := 3) (factors := [(2, 4), (7, 2), (13, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_128024081 : Nat.Prime 128024081 :=
  lucasRow (root := 3) (factors := [(2, 4), (5, 1), (157, 1), (10193, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_157, List.forall_mem_cons.mpr ⟨prime_10193, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_128787641 : Nat.Prime 128787641 :=
  lucasRow (root := 3) (factors := [(2, 3), (5, 1), (31, 1), (283, 1), (367, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_31, List.forall_mem_cons.mpr ⟨prime_283, List.forall_mem_cons.mpr ⟨prime_367, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_1831 : Nat.Prime 1831 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (5, 1), (61, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_61, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_129554237 : Nat.Prime 129554237 :=
  lucasRow (root := 2) (factors := [(2, 2), (7, 2), (19, 2), (1831, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_cons.mpr ⟨prime_1831, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_757 : Nat.Prime 757 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 3), (7, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_27253 : Nat.Prime 27253 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 2), (757, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_757, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_130323847 : Nat.Prime 130323847 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (797, 1), (27253, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_797, List.forall_mem_cons.mpr ⟨prime_27253, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_6367 : Nat.Prime 6367 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (1061, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_1061, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_131096531 : Nat.Prime 131096531 :=
  lucasRow (root := 2) (factors := [(2, 1), (5, 1), (29, 1), (71, 1), (6367, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_29, List.forall_mem_cons.mpr ⟨prime_71, List.forall_mem_cons.mpr ⟨prime_6367, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_1759 : Nat.Prime 1759 :=
  lucasRow (root := 6) (factors := [(2, 1), (3, 1), (293, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_293, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_131872231 : Nat.Prime 131872231 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 2), (5, 1), (7, 2), (17, 1), (1759, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_cons.mpr ⟨prime_1759, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_18097 : Nat.Prime 18097 :=
  lucasRow (root := 5) (factors := [(2, 4), (3, 1), (13, 1), (29, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_29, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_132651011 : Nat.Prime 132651011 :=
  lucasRow (root := 2) (factors := [(2, 1), (5, 1), (733, 1), (18097, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_733, List.forall_mem_cons.mpr ⟨prime_18097, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_11119403 : Nat.Prime 11119403 :=
  lucasRow (root := 2) (factors := [(2, 1), (7, 1), (173, 1), (4591, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_173, List.forall_mem_cons.mpr ⟨prime_4591, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_133432837 : Nat.Prime 133432837 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 1), (11119403, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_11119403, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_1242757 : Nat.Prime 1242757 :=
  lucasRow (root := 5) (factors := [(2, 2), (3, 3), (37, 1), (311, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_37, List.forall_mem_cons.mpr ⟨prime_311, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_134217757 : Nat.Prime 134217757 :=
  lucasRow (root := 5) (factors := [(2, 2), (3, 3), (1242757, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_1242757, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_9437 : Nat.Prime 9437 :=
  lucasRow (root := 2) (factors := [(2, 2), (7, 1), (337, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_337, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_135005723 : Nat.Prime 135005723 :=
  lucasRow (root := 2) (factors := [(2, 1), (23, 1), (311, 1), (9437, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_23, List.forall_mem_cons.mpr ⟨prime_311, List.forall_mem_cons.mpr ⟨prime_9437, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_543187 : Nat.Prime 543187 :=
  lucasRow (root := 7) (factors := [(2, 1), (3, 4), (7, 1), (479, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_479, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_135796751 : Nat.Prime 135796751 :=
  lucasRow (root := 17) (factors := [(2, 1), (5, 3), (543187, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_543187, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_136590877 : Nat.Prime 136590877 :=
  lucasRow (root := 6) (factors := [(2, 2), (3, 2), (43, 1), (88237, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_43, List.forall_mem_cons.mpr ⟨prime_88237, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_2111 : Nat.Prime 2111 :=
  lucasRow (root := 7) (factors := [(2, 1), (5, 1), (211, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_211, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_137388103 : Nat.Prime 137388103 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (2111, 1), (10847, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_2111, List.forall_mem_cons.mpr ⟨prime_10847, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_705043 : Nat.Prime 705043 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 2), (13, 1), (23, 1), (131, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_23, List.forall_mem_cons.mpr ⟨prime_131, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_138188429 : Nat.Prime 138188429 :=
  lucasRow (root := 2) (factors := [(2, 2), (7, 2), (705043, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_705043, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_22447 : Nat.Prime 22447 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 2), (29, 1), (43, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_29, List.forall_mem_cons.mpr ⟨prime_43, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_11582653 : Nat.Prime 11582653 :=
  lucasRow (root := 5) (factors := [(2, 2), (3, 1), (43, 1), (22447, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_43, List.forall_mem_cons.mpr ⟨prime_22447, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_138991837 : Nat.Prime 138991837 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 1), (11582653, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_11582653, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_15461 : Nat.Prime 15461 :=
  lucasRow (root := 2) (factors := [(2, 2), (5, 1), (773, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_773, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_139798363 : Nat.Prime 139798363 :=
  lucasRow (root := 5) (factors := [(2, 1), (3, 1), (11, 1), (137, 1), (15461, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_137, List.forall_mem_cons.mpr ⟨prime_15461, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_140608021 : Nat.Prime 140608021 :=
  lucasRow (root := 13) (factors := [(2, 2), (3, 1), (5, 1), (7, 1), (17, 1), (47, 1), (419, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_cons.mpr ⟨prime_47, List.forall_mem_cons.mpr ⟨prime_419, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_115163 : Nat.Prime 115163 :=
  lucasRow (root := 2) (factors := [(2, 1), (71, 1), (811, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_71, List.forall_mem_cons.mpr ⟨prime_811, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_230327 : Nat.Prime 230327 :=
  lucasRow (root := 5) (factors := [(2, 1), (115163, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_115163, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_141420779 : Nat.Prime 141420779 :=
  lucasRow (root := 2) (factors := [(2, 1), (307, 1), (230327, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_307, List.forall_mem_cons.mpr ⟨prime_230327, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_557 : Nat.Prime 557 :=
  lucasRow (root := 2) (factors := [(2, 2), (139, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_139, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_211661 : Nat.Prime 211661 :=
  lucasRow (root := 2) (factors := [(2, 2), (5, 1), (19, 1), (557, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_cons.mpr ⟨prime_557, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_423323 : Nat.Prime 423323 :=
  lucasRow (root := 2) (factors := [(2, 1), (211661, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_211661, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_846647 : Nat.Prime 846647 :=
  lucasRow (root := 5) (factors := [(2, 1), (423323, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_423323, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_142236697 : Nat.Prime 142236697 :=
  lucasRow (root := 10) (factors := [(2, 3), (3, 1), (7, 1), (846647, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_846647, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_24733 : Nat.Prime 24733 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 3), (229, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_229, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_143055673 : Nat.Prime 143055673 :=
  lucasRow (root := 5) (factors := [(2, 3), (3, 1), (241, 1), (24733, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_241, List.forall_mem_cons.mpr ⟨prime_24733, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_5261 : Nat.Prime 5261 :=
  lucasRow (root := 2) (factors := [(2, 2), (5, 1), (263, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_263, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_143877829 : Nat.Prime 143877829 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 1), (43, 1), (53, 1), (5261, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_43, List.forall_mem_cons.mpr ⟨prime_53, List.forall_mem_cons.mpr ⟨prime_5261, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_31567 : Nat.Prime 31567 :=
  lucasRow (root := 6) (factors := [(2, 1), (3, 1), (5261, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5261, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_144703129 : Nat.Prime 144703129 :=
  lucasRow (root := 11) (factors := [(2, 3), (3, 1), (191, 1), (31567, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_191, List.forall_mem_cons.mpr ⟨prime_31567, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_3319 : Nat.Prime 3319 :=
  lucasRow (root := 6) (factors := [(2, 1), (3, 1), (7, 1), (79, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_79, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_1732519 : Nat.Prime 1732519 :=
  lucasRow (root := 12) (factors := [(2, 1), (3, 2), (29, 1), (3319, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_29, List.forall_mem_cons.mpr ⟨prime_3319, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_145531597 : Nat.Prime 145531597 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 1), (7, 1), (1732519, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_1732519, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_1499 : Nat.Prime 1499 :=
  lucasRow (root := 2) (factors := [(2, 1), (7, 1), (107, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_107, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_2999 : Nat.Prime 2999 :=
  lucasRow (root := 17) (factors := [(2, 1), (1499, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_1499, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_146363197 : Nat.Prime 146363197 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 1), (7, 2), (83, 1), (2999, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_83, List.forall_mem_cons.mpr ⟨prime_2999, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_266663 : Nat.Prime 266663 :=
  lucasRow (root := 10) (factors := [(2, 1), (11, 1), (17, 1), (23, 1), (31, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_cons.mpr ⟨prime_23, List.forall_mem_cons.mpr ⟨prime_31, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_147197977 : Nat.Prime 147197977 :=
  lucasRow (root := 7) (factors := [(2, 3), (3, 1), (23, 1), (266663, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_23, List.forall_mem_cons.mpr ⟨prime_266663, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_48889 : Nat.Prime 48889 :=
  lucasRow (root := 34) (factors := [(2, 3), (3, 2), (7, 1), (97, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_97, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_148035893 : Nat.Prime 148035893 :=
  lucasRow (root := 2) (factors := [(2, 2), (757, 1), (48889, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_757, List.forall_mem_cons.mpr ⟨prime_48889, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_148877009 : Nat.Prime 148877009 :=
  lucasRow (root := 3) (factors := [(2, 4), (7, 1), (19, 1), (43, 1), (1627, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_cons.mpr ⟨prime_43, List.forall_mem_cons.mpr ⟨prime_1627, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_4621 : Nat.Prime 4621 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 1), (5, 1), (7, 1), (11, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_166357 : Nat.Prime 166357 :=
  lucasRow (root := 5) (factors := [(2, 2), (3, 2), (4621, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_4621, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_149721301 : Nat.Prime 149721301 :=
  lucasRow (root := 14) (factors := [(2, 2), (3, 2), (5, 2), (166357, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_166357, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_15913 : Nat.Prime 15913 :=
  lucasRow (root := 5) (factors := [(2, 3), (3, 2), (13, 1), (17, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_150568807 : Nat.Prime 150568807 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (19, 1), (83, 1), (15913, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_cons.mpr ⟨prime_83, List.forall_mem_cons.mpr ⟨prime_15913, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_151419439 : Nat.Prime 151419439 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 2), (31, 1), (89, 1), (3049, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_31, List.forall_mem_cons.mpr ⟨prime_89, List.forall_mem_cons.mpr ⟨prime_3049, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_3449 : Nat.Prime 3449 :=
  lucasRow (root := 3) (factors := [(2, 3), (431, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_431, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_152273351 : Nat.Prime 152273351 :=
  lucasRow (root := 38) (factors := [(2, 1), (5, 2), (883, 1), (3449, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_883, List.forall_mem_cons.mpr ⟨prime_3449, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_40813 : Nat.Prime 40813 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 1), (19, 1), (179, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_cons.mpr ⟨prime_179, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_76565189 : Nat.Prime 76565189 :=
  lucasRow (root := 2) (factors := [(2, 2), (7, 1), (67, 1), (40813, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_67, List.forall_mem_cons.mpr ⟨prime_40813, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_153130379 : Nat.Prime 153130379 :=
  lucasRow (root := 2) (factors := [(2, 1), (76565189, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_76565189, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_4812209 : Nat.Prime 4812209 :=
  lucasRow (root := 3) (factors := [(2, 4), (67, 3)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_67, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_153990689 : Nat.Prime 153990689 :=
  lucasRow (root := 3) (factors := [(2, 5), (4812209, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_4812209, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_759089 : Nat.Prime 759089 :=
  lucasRow (root := 3) (factors := [(2, 4), (11, 1), (19, 1), (227, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_cons.mpr ⟨prime_227, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_154854157 : Nat.Prime 154854157 :=
  lucasRow (root := 5) (factors := [(2, 2), (3, 1), (17, 1), (759089, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_cons.mpr ⟨prime_759089, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_155720881 : Nat.Prime 155720881 :=
  lucasRow (root := 17) (factors := [(2, 4), (3, 4), (5, 1), (7, 1), (3433, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_3433, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_156590851 : Nat.Prime 156590851 :=
  lucasRow (root := 10) (factors := [(2, 1), (3, 1), (5, 2), (13, 1), (131, 1), (613, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_131, List.forall_mem_cons.mpr ⟨prime_613, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_90289 : Nat.Prime 90289 :=
  lucasRow (root := 23) (factors := [(2, 4), (3, 3), (11, 1), (19, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_157464017 : Nat.Prime 157464017 :=
  lucasRow (root := 3) (factors := [(2, 4), (109, 1), (90289, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_109, List.forall_mem_cons.mpr ⟨prime_90289, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_13963 : Nat.Prime 13963 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (13, 1), (179, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_179, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_8796691 : Nat.Prime 8796691 :=
  lucasRow (root := 7) (factors := [(2, 1), (3, 2), (5, 1), (7, 1), (13963, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_13963, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_158340439 : Nat.Prime 158340439 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 2), (8796691, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_8796691, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_44351 : Nat.Prime 44351 :=
  lucasRow (root := 19) (factors := [(2, 1), (5, 2), (887, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_887, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_159220091 : Nat.Prime 159220091 :=
  lucasRow (root := 2) (factors := [(2, 1), (5, 1), (359, 1), (44351, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_359, List.forall_mem_cons.mpr ⟨prime_44351, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_160103017 : Nat.Prime 160103017 :=
  lucasRow (root := 5) (factors := [(2, 3), (3, 2), (73, 1), (83, 1), (367, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_73, List.forall_mem_cons.mpr ⟨prime_83, List.forall_mem_cons.mpr ⟨prime_367, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_24571 : Nat.Prime 24571 :=
  lucasRow (root := 7) (factors := [(2, 1), (3, 3), (5, 1), (7, 1), (13, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_160989193 : Nat.Prime 160989193 :=
  lucasRow (root := 5) (factors := [(2, 3), (3, 2), (7, 1), (13, 1), (24571, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_24571, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_354997 : Nat.Prime 354997 :=
  lucasRow (root := 13) (factors := [(2, 2), (3, 3), (19, 1), (173, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_cons.mpr ⟨prime_173, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_40469659 : Nat.Prime 40469659 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 1), (19, 1), (354997, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_cons.mpr ⟨prime_354997, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_161878637 : Nat.Prime 161878637 :=
  lucasRow (root := 2) (factors := [(2, 2), (40469659, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_40469659, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_10597 : Nat.Prime 10597 :=
  lucasRow (root := 5) (factors := [(2, 2), (3, 1), (883, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_883, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_169553 : Nat.Prime 169553 :=
  lucasRow (root := 3) (factors := [(2, 4), (10597, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_10597, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_339107 : Nat.Prime 339107 :=
  lucasRow (root := 2) (factors := [(2, 1), (169553, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_169553, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_162771361 : Nat.Prime 162771361 :=
  lucasRow (root := 19) (factors := [(2, 5), (3, 1), (5, 1), (339107, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_339107, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_827 : Nat.Prime 827 :=
  lucasRow (root := 2) (factors := [(2, 1), (7, 1), (59, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_59, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_219983 : Nat.Prime 219983 :=
  lucasRow (root := 10) (factors := [(2, 1), (7, 1), (19, 1), (827, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_cons.mpr ⟨prime_827, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_163667353 : Nat.Prime 163667353 :=
  lucasRow (root := 7) (factors := [(2, 3), (3, 1), (31, 1), (219983, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_31, List.forall_mem_cons.mpr ⟨prime_219983, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_2399 : Nat.Prime 2399 :=
  lucasRow (root := 11) (factors := [(2, 1), (11, 1), (109, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_109, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_164566603 : Nat.Prime 164566603 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 2), (37, 1), (103, 1), (2399, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_37, List.forall_mem_cons.mpr ⟨prime_103, List.forall_mem_cons.mpr ⟨prime_2399, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_42979 : Nat.Prime 42979 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (13, 1), (19, 1), (29, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_cons.mpr ⟨prime_29, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_165469151 : Nat.Prime 165469151 :=
  lucasRow (root := 7) (factors := [(2, 1), (5, 2), (7, 1), (11, 1), (42979, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_42979, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_1303 : Nat.Prime 1303 :=
  lucasRow (root := 6) (factors := [(2, 1), (3, 1), (7, 1), (31, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_31, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_20849 : Nat.Prime 20849 :=
  lucasRow (root := 3) (factors := [(2, 4), (1303, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_1303, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_166375021 : Nat.Prime 166375021 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 1), (5, 1), (7, 1), (19, 1), (20849, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_cons.mpr ⟨prime_20849, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_167284177 : Nat.Prime 167284177 :=
  lucasRow (root := 10) (factors := [(2, 4), (3, 1), (83, 1), (199, 1), (211, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_83, List.forall_mem_cons.mpr ⟨prime_199, List.forall_mem_cons.mpr ⟨prime_211, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_168196649 : Nat.Prime 168196649 :=
  lucasRow (root := 3) (factors := [(2, 3), (21024581, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_21024581, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_2039 : Nat.Prime 2039 :=
  lucasRow (root := 7) (factors := [(2, 1), (1019, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_1019, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_28547 : Nat.Prime 28547 :=
  lucasRow (root := 2) (factors := [(2, 1), (7, 1), (2039, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_2039, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_169112429 : Nat.Prime 169112429 :=
  lucasRow (root := 2) (factors := [(2, 2), (1481, 1), (28547, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_1481, List.forall_mem_cons.mpr ⟨prime_28547, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_14029 : Nat.Prime 14029 :=
  lucasRow (root := 6) (factors := [(2, 2), (3, 1), (7, 1), (167, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_167, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_170031481 : Nat.Prime 170031481 :=
  lucasRow (root := 31) (factors := [(2, 3), (3, 1), (5, 1), (101, 1), (14029, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_101, List.forall_mem_cons.mpr ⟨prime_14029, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_307471 : Nat.Prime 307471 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (5, 1), (37, 1), (277, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_37, List.forall_mem_cons.mpr ⟨prime_277, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_170953877 : Nat.Prime 170953877 :=
  lucasRow (root := 2) (factors := [(2, 2), (139, 1), (307471, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_139, List.forall_mem_cons.mpr ⟨prime_307471, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_3229 : Nat.Prime 3229 :=
  lucasRow (root := 6) (factors := [(2, 2), (3, 1), (269, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_269, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_5323 : Nat.Prime 5323 :=
  lucasRow (root := 5) (factors := [(2, 1), (3, 1), (887, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_887, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_171879671 : Nat.Prime 171879671 :=
  lucasRow (root := 13) (factors := [(2, 1), (5, 1), (3229, 1), (5323, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_3229, List.forall_mem_cons.mpr ⟨prime_5323, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_1800091 : Nat.Prime 1800091 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 3), (5, 1), (59, 1), (113, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_59, List.forall_mem_cons.mpr ⟨prime_113, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_172808737 : Nat.Prime 172808737 :=
  lucasRow (root := 5) (factors := [(2, 5), (3, 1), (1800091, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_1800091, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_203921 : Nat.Prime 203921 :=
  lucasRow (root := 3) (factors := [(2, 4), (5, 1), (2549, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_2549, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_407843 : Nat.Prime 407843 :=
  lucasRow (root := 2) (factors := [(2, 1), (203921, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_203921, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_173741119 : Nat.Prime 173741119 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (71, 1), (407843, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_71, List.forall_mem_cons.mpr ⟨prime_407843, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_174676883 : Nat.Prime 174676883 :=
  lucasRow (root := 2) (factors := [(2, 1), (73, 1), (311, 1), (3847, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_73, List.forall_mem_cons.mpr ⟨prime_311, List.forall_mem_cons.mpr ⟨prime_3847, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_78121 : Nat.Prime 78121 :=
  lucasRow (root := 11) (factors := [(2, 3), (3, 2), (5, 1), (7, 1), (31, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_31, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_175616009 : Nat.Prime 175616009 :=
  lucasRow (root := 3) (factors := [(2, 3), (281, 1), (78121, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_281, List.forall_mem_cons.mpr ⟨prime_78121, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_314161 : Nat.Prime 314161 :=
  lucasRow (root := 37) (factors := [(2, 4), (3, 1), (5, 1), (7, 1), (11, 1), (17, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_176558483 : Nat.Prime 176558483 :=
  lucasRow (root := 2) (factors := [(2, 1), (281, 1), (314161, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_281, List.forall_mem_cons.mpr ⟨prime_314161, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_576313 : Nat.Prime 576313 :=
  lucasRow (root := 7) (factors := [(2, 3), (3, 1), (11, 1), (37, 1), (59, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_37, List.forall_mem_cons.mpr ⟨prime_59, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_88752203 : Nat.Prime 88752203 :=
  lucasRow (root := 2) (factors := [(2, 1), (7, 1), (11, 1), (576313, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_576313, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_177504407 : Nat.Prime 177504407 :=
  lucasRow (root := 5) (factors := [(2, 1), (88752203, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_88752203, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_178453591 : Nat.Prime 178453591 :=
  lucasRow (root := 6) (factors := [(2, 1), (3, 1), (5, 1), (7, 2), (17, 1), (37, 1), (193, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_cons.mpr ⟨prime_37, List.forall_mem_cons.mpr ⟨prime_193, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_56417 : Nat.Prime 56417 :=
  lucasRow (root := 3) (factors := [(2, 5), (41, 1), (43, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_41, List.forall_mem_cons.mpr ⟨prime_43, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_1692511 : Nat.Prime 1692511 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (5, 1), (56417, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_56417, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_179406167 : Nat.Prime 179406167 :=
  lucasRow (root := 5) (factors := [(2, 1), (53, 1), (1692511, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_53, List.forall_mem_cons.mpr ⟨prime_1692511, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_180362137 : Nat.Prime 180362137 :=
  lucasRow (root := 5) (factors := [(2, 3), (3, 1), (19, 1), (23, 1), (29, 1), (593, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_cons.mpr ⟨prime_23, List.forall_mem_cons.mpr ⟨prime_29, List.forall_mem_cons.mpr ⟨prime_593, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_181321501 : Nat.Prime 181321501 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 1), (5, 3), (109, 1), (1109, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_109, List.forall_mem_cons.mpr ⟨prime_1109, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_182284279 : Nat.Prime 182284279 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (11, 1), (31, 1), (41, 2), (53, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_31, List.forall_mem_cons.mpr ⟨prime_41, List.forall_mem_cons.mpr ⟨prime_53, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_7121 : Nat.Prime 7121 :=
  lucasRow (root := 3) (factors := [(2, 4), (5, 1), (89, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_89, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_14243 : Nat.Prime 14243 :=
  lucasRow (root := 2) (factors := [(2, 1), (7121, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7121, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_183250439 : Nat.Prime 183250439 :=
  lucasRow (root := 7) (factors := [(2, 1), (7, 1), (919, 1), (14243, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_919, List.forall_mem_cons.mpr ⟨prime_14243, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_1063 : Nat.Prime 1063 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 2), (59, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_59, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_1187 : Nat.Prime 1187 :=
  lucasRow (root := 2) (factors := [(2, 1), (593, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_593, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_184220027 : Nat.Prime 184220027 :=
  lucasRow (root := 2) (factors := [(2, 1), (73, 1), (1063, 1), (1187, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_73, List.forall_mem_cons.mpr ⟨prime_1063, List.forall_mem_cons.mpr ⟨prime_1187, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_73141 : Nat.Prime 73141 :=
  lucasRow (root := 7) (factors := [(2, 2), (3, 1), (5, 1), (23, 1), (53, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_23, List.forall_mem_cons.mpr ⟨prime_53, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_185193013 : Nat.Prime 185193013 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 1), (211, 1), (73141, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_211, List.forall_mem_cons.mpr ⟨prime_73141, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_7759 : Nat.Prime 7759 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 2), (431, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_431, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_186169447 : Nat.Prime 186169447 :=
  lucasRow (root := 5) (factors := [(2, 1), (3, 2), (31, 1), (43, 1), (7759, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_31, List.forall_mem_cons.mpr ⟨prime_43, List.forall_mem_cons.mpr ⟨prime_7759, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_187149257 : Nat.Prime 187149257 :=
  lucasRow (root := 5) (factors := [(2, 3), (7, 1), (37, 1), (41, 1), (2203, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_37, List.forall_mem_cons.mpr ⟨prime_41, List.forall_mem_cons.mpr ⟨prime_2203, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_188132537 : Nat.Prime 188132537 :=
  lucasRow (root := 3) (factors := [(2, 3), (107, 1), (271, 1), (811, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_107, List.forall_mem_cons.mpr ⟨prime_271, List.forall_mem_cons.mpr ⟨prime_811, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_102337 : Nat.Prime 102337 :=
  lucasRow (root := 5) (factors := [(2, 6), (3, 1), (13, 1), (41, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_41, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_409349 : Nat.Prime 409349 :=
  lucasRow (root := 2) (factors := [(2, 2), (102337, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_102337, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_189119239 : Nat.Prime 189119239 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (7, 1), (11, 1), (409349, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_409349, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_110017 : Nat.Prime 110017 :=
  lucasRow (root := 5) (factors := [(2, 6), (3, 2), (191, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_191, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_190109377 : Nat.Prime 190109377 :=
  lucasRow (root := 7) (factors := [(2, 6), (3, 3), (110017, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_110017, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_35521 : Nat.Prime 35521 :=
  lucasRow (root := 7) (factors := [(2, 6), (3, 1), (5, 1), (37, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_37, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_191102981 : Nat.Prime 191102981 :=
  lucasRow (root := 2) (factors := [(2, 2), (5, 1), (269, 1), (35521, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_269, List.forall_mem_cons.mpr ⟨prime_35521, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_8329 : Nat.Prime 8329 :=
  lucasRow (root := 7) (factors := [(2, 3), (3, 1), (347, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_347, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_192100057 : Nat.Prime 192100057 :=
  lucasRow (root := 5) (factors := [(2, 3), (3, 1), (31, 2), (8329, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_31, List.forall_mem_cons.mpr ⟨prime_8329, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_96550313 : Nat.Prime 96550313 :=
  lucasRow (root := 3) (factors := [(2, 3), (53, 1), (61, 1), (3733, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_53, List.forall_mem_cons.mpr ⟨prime_61, List.forall_mem_cons.mpr ⟨prime_3733, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_193100627 : Nat.Prime 193100627 :=
  lucasRow (root := 2) (factors := [(2, 1), (96550313, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_96550313, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_47809 : Nat.Prime 47809 :=
  lucasRow (root := 7) (factors := [(2, 6), (3, 2), (83, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_83, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_194104541 : Nat.Prime 194104541 :=
  lucasRow (root := 2) (factors := [(2, 2), (5, 1), (7, 1), (29, 1), (47809, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_29, List.forall_mem_cons.mpr ⟨prime_47809, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_4013 : Nat.Prime 4013 :=
  lucasRow (root := 2) (factors := [(2, 2), (17, 1), (59, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_cons.mpr ⟨prime_59, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_195112061 : Nat.Prime 195112061 :=
  lucasRow (root := 14) (factors := [(2, 2), (5, 1), (11, 1), (13, 1), (17, 1), (4013, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_cons.mpr ⟨prime_4013, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_6689 : Nat.Prime 6689 :=
  lucasRow (root := 3) (factors := [(2, 5), (11, 1), (19, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_133781 : Nat.Prime 133781 :=
  lucasRow (root := 2) (factors := [(2, 2), (5, 1), (6689, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_6689, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_196122947 : Nat.Prime 196122947 :=
  lucasRow (root := 2) (factors := [(2, 1), (733, 1), (133781, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_733, List.forall_mem_cons.mpr ⟨prime_133781, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_2899079 : Nat.Prime 2899079 :=
  lucasRow (root := 21) (factors := [(2, 1), (7, 1), (13, 1), (17, 1), (937, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_cons.mpr ⟨prime_937, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_197137373 : Nat.Prime 197137373 :=
  lucasRow (root := 2) (factors := [(2, 2), (17, 1), (2899079, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_cons.mpr ⟨prime_2899079, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_1301 : Nat.Prime 1301 :=
  lucasRow (root := 2) (factors := [(2, 2), (5, 2), (13, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_5077 : Nat.Prime 5077 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 3), (47, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_47, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_198155311 : Nat.Prime 198155311 :=
  lucasRow (root := 6) (factors := [(2, 1), (3, 1), (5, 1), (1301, 1), (5077, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_1301, List.forall_mem_cons.mpr ⟨prime_5077, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_7867 : Nat.Prime 7867 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 2), (19, 1), (23, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_cons.mpr ⟨prime_23, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_6329 : Nat.Prime 6329 :=
  lucasRow (root := 3) (factors := [(2, 3), (7, 1), (113, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_113, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_12659 : Nat.Prime 12659 :=
  lucasRow (root := 2) (factors := [(2, 1), (6329, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_6329, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_199176707 : Nat.Prime 199176707 :=
  lucasRow (root := 2) (factors := [(2, 1), (7867, 1), (12659, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7867, List.forall_mem_cons.mpr ⟨prime_12659, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_80209 : Nat.Prime 80209 :=
  lucasRow (root := 14) (factors := [(2, 4), (3, 2), (557, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_557, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_50050417 : Nat.Prime 50050417 :=
  lucasRow (root := 5) (factors := [(2, 4), (3, 1), (13, 1), (80209, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_80209, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_200201669 : Nat.Prime 200201669 :=
  lucasRow (root := 2) (factors := [(2, 2), (50050417, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_50050417, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_29411 : Nat.Prime 29411 :=
  lucasRow (root := 2) (factors := [(2, 1), (5, 1), (17, 1), (173, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_cons.mpr ⟨prime_173, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_201230063 : Nat.Prime 201230063 :=
  lucasRow (root := 5) (factors := [(2, 1), (11, 1), (311, 1), (29411, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_311, List.forall_mem_cons.mpr ⟨prime_29411, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_7589 : Nat.Prime 7589 :=
  lucasRow (root := 2) (factors := [(2, 2), (7, 1), (271, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_271, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_202262029 : Nat.Prime 202262029 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 1), (2221, 1), (7589, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_2221, List.forall_mem_cons.mpr ⟨prime_7589, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_1933 : Nat.Prime 1933 :=
  lucasRow (root := 5) (factors := [(2, 2), (3, 1), (7, 1), (23, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_23, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_26293 : Nat.Prime 26293 :=
  lucasRow (root := 6) (factors := [(2, 2), (3, 1), (7, 1), (313, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_313, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_203297477 : Nat.Prime 203297477 :=
  lucasRow (root := 2) (factors := [(2, 2), (1933, 1), (26293, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_1933, List.forall_mem_cons.mpr ⟨prime_26293, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_425701 : Nat.Prime 425701 :=
  lucasRow (root := 18) (factors := [(2, 2), (3, 2), (5, 2), (11, 1), (43, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_43, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_17028041 : Nat.Prime 17028041 :=
  lucasRow (root := 6) (factors := [(2, 3), (5, 1), (425701, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_425701, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_204336493 : Nat.Prime 204336493 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 1), (17028041, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_17028041, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_7109 : Nat.Prime 7109 :=
  lucasRow (root := 2) (factors := [(2, 2), (1777, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_1777, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_205379011 : Nat.Prime 205379011 :=
  lucasRow (root := 10) (factors := [(2, 1), (3, 3), (5, 1), (107, 1), (7109, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_107, List.forall_mem_cons.mpr ⟨prime_7109, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_25803137 : Nat.Prime 25803137 :=
  lucasRow (root := 3) (factors := [(2, 7), (199, 1), (1013, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_199, List.forall_mem_cons.mpr ⟨prime_1013, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_206425097 : Nat.Prime 206425097 :=
  lucasRow (root := 3) (factors := [(2, 3), (25803137, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_25803137, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_601 : Nat.Prime 601 :=
  lucasRow (root := 7) (factors := [(2, 3), (3, 1), (5, 2)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_7213 : Nat.Prime 7213 :=
  lucasRow (root := 5) (factors := [(2, 2), (3, 1), (601, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_601, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_207474733 : Nat.Prime 207474733 :=
  lucasRow (root := 5) (factors := [(2, 2), (3, 2), (17, 1), (47, 1), (7213, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_cons.mpr ⟨prime_47, List.forall_mem_cons.mpr ⟨prime_7213, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_5441 : Nat.Prime 5441 :=
  lucasRow (root := 3) (factors := [(2, 6), (5, 1), (17, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_10883 : Nat.Prime 10883 :=
  lucasRow (root := 2) (factors := [(2, 1), (5441, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5441, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_21767 : Nat.Prime 21767 :=
  lucasRow (root := 5) (factors := [(2, 1), (10883, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_10883, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_104263931 : Nat.Prime 104263931 :=
  lucasRow (root := 2) (factors := [(2, 1), (5, 1), (479, 1), (21767, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_479, List.forall_mem_cons.mpr ⟨prime_21767, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_208527863 : Nat.Prime 208527863 :=
  lucasRow (root := 5) (factors := [(2, 1), (104263931, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_104263931, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_52396147 : Nat.Prime 52396147 :=
  lucasRow (root := 5) (factors := [(2, 1), (3, 9), (11, 3)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_209584589 : Nat.Prime 209584589 :=
  lucasRow (root := 2) (factors := [(2, 2), (52396147, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_52396147, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_21407 : Nat.Prime 21407 :=
  lucasRow (root := 5) (factors := [(2, 1), (7, 1), (11, 1), (139, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_139, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_210644881 : Nat.Prime 210644881 :=
  lucasRow (root := 11) (factors := [(2, 4), (3, 1), (5, 1), (41, 1), (21407, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_41, List.forall_mem_cons.mpr ⟨prime_21407, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_37537 : Nat.Prime 37537 :=
  lucasRow (root := 13) (factors := [(2, 5), (3, 1), (17, 1), (23, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_cons.mpr ⟨prime_23, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_3528479 : Nat.Prime 3528479 :=
  lucasRow (root := 11) (factors := [(2, 1), (47, 1), (37537, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_47, List.forall_mem_cons.mpr ⟨prime_37537, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_211708741 : Nat.Prime 211708741 :=
  lucasRow (root := 7) (factors := [(2, 2), (3, 1), (5, 1), (3528479, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_3528479, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_8537 : Nat.Prime 8537 :=
  lucasRow (root := 3) (factors := [(2, 3), (11, 1), (97, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_97, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_212776189 : Nat.Prime 212776189 :=
  lucasRow (root := 7) (factors := [(2, 2), (3, 1), (31, 1), (67, 1), (8537, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_31, List.forall_mem_cons.mpr ⟨prime_67, List.forall_mem_cons.mpr ⟨prime_8537, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_71473 : Nat.Prime 71473 :=
  lucasRow (root := 5) (factors := [(2, 4), (3, 1), (1489, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_1489, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_213847217 : Nat.Prime 213847217 :=
  lucasRow (root := 5) (factors := [(2, 4), (11, 1), (17, 1), (71473, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_cons.mpr ⟨prime_71473, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_7487 : Nat.Prime 7487 :=
  lucasRow (root := 5) (factors := [(2, 1), (19, 1), (197, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_cons.mpr ⟨prime_197, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_214921823 : Nat.Prime 214921823 :=
  lucasRow (root := 5) (factors := [(2, 1), (31, 1), (463, 1), (7487, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_31, List.forall_mem_cons.mpr ⟨prime_463, List.forall_mem_cons.mpr ⟨prime_7487, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_3617 : Nat.Prime 3617 :=
  lucasRow (root := 3) (factors := [(2, 5), (113, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_113, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_216000007 : Nat.Prime 216000007 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (37, 1), (269, 1), (3617, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_37, List.forall_mem_cons.mpr ⟨prime_269, List.forall_mem_cons.mpr ⟨prime_3617, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_197347 : Nat.Prime 197347 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 1), (31, 1), (1061, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_31, List.forall_mem_cons.mpr ⟨prime_1061, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_1973471 : Nat.Prime 1973471 :=
  lucasRow (root := 11) (factors := [(2, 1), (5, 1), (197347, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_197347, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_217081811 : Nat.Prime 217081811 :=
  lucasRow (root := 2) (factors := [(2, 1), (5, 1), (11, 1), (1973471, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_1973471, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_21816721 : Nat.Prime 21816721 :=
  lucasRow (root := 21) (factors := [(2, 4), (3, 2), (5, 1), (157, 1), (193, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_157, List.forall_mem_cons.mpr ⟨prime_193, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_218167211 : Nat.Prime 218167211 :=
  lucasRow (root := 6) (factors := [(2, 1), (5, 1), (21816721, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_21816721, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_3467 : Nat.Prime 3467 :=
  lucasRow (root := 2) (factors := [(2, 1), (1733, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_1733, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_69341 : Nat.Prime 69341 :=
  lucasRow (root := 3) (factors := [(2, 2), (5, 1), (3467, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_3467, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_219256243 : Nat.Prime 219256243 :=
  lucasRow (root := 5) (factors := [(2, 1), (3, 1), (17, 1), (31, 1), (69341, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_cons.mpr ⟨prime_31, List.forall_mem_cons.mpr ⟨prime_69341, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_2160283 : Nat.Prime 2160283 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (37, 2), (263, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_37, List.forall_mem_cons.mpr ⟨prime_263, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_220348867 : Nat.Prime 220348867 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 1), (17, 1), (2160283, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_cons.mpr ⟨prime_2160283, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_221445181 : Nat.Prime 221445181 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 2), (5, 1), (11, 1), (97, 1), (1153, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_97, List.forall_mem_cons.mpr ⟨prime_1153, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_222545051 : Nat.Prime 222545051 :=
  lucasRow (root := 2) (factors := [(2, 1), (5, 2), (7, 1), (13, 1), (59, 1), (829, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_59, List.forall_mem_cons.mpr ⟨prime_829, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_7507 : Nat.Prime 7507 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 3), (139, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_139, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_15974897 : Nat.Prime 15974897 :=
  lucasRow (root := 3) (factors := [(2, 4), (7, 1), (19, 1), (7507, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_cons.mpr ⟨prime_7507, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_223648559 : Nat.Prime 223648559 :=
  lucasRow (root := 7) (factors := [(2, 1), (7, 1), (15974897, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_15974897, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_121621 : Nat.Prime 121621 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 1), (5, 1), (2027, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_2027, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_1459453 : Nat.Prime 1459453 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 1), (121621, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_121621, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_224755763 : Nat.Prime 224755763 :=
  lucasRow (root := 2) (factors := [(2, 1), (7, 1), (11, 1), (1459453, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_1459453, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_705833 : Nat.Prime 705833 :=
  lucasRow (root := 3) (factors := [(2, 3), (83, 1), (1063, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_83, List.forall_mem_cons.mpr ⟨prime_1063, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_225866561 : Nat.Prime 225866561 :=
  lucasRow (root := 3) (factors := [(2, 6), (5, 1), (705833, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_705833, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_226981003 : Nat.Prime 226981003 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 1), (41, 1), (277, 1), (3331, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_41, List.forall_mem_cons.mpr ⟨prime_277, List.forall_mem_cons.mpr ⟨prime_3331, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_1471 : Nat.Prime 1471 :=
  lucasRow (root := 6) (factors := [(2, 1), (3, 1), (5, 1), (7, 2)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_4386523 : Nat.Prime 4386523 :=
  lucasRow (root := 12) (factors := [(2, 1), (3, 1), (7, 1), (71, 1), (1471, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_71, List.forall_mem_cons.mpr ⟨prime_1471, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_228099197 : Nat.Prime 228099197 :=
  lucasRow (root := 2) (factors := [(2, 2), (13, 1), (4386523, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_4386523, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_15467 : Nat.Prime 15467 :=
  lucasRow (root := 5) (factors := [(2, 1), (11, 1), (19, 1), (37, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_cons.mpr ⟨prime_37, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_229220941 : Nat.Prime 229220941 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 1), (5, 1), (13, 1), (19, 1), (15467, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_cons.mpr ⟨prime_15467, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_7639 : Nat.Prime 7639 :=
  lucasRow (root := 7) (factors := [(2, 1), (3, 1), (19, 1), (67, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_cons.mpr ⟨prime_67, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_3769 : Nat.Prime 3769 :=
  lucasRow (root := 7) (factors := [(2, 3), (3, 1), (157, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_157, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_15077 : Nat.Prime 15077 :=
  lucasRow (root := 2) (factors := [(2, 2), (3769, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3769, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_230346407 : Nat.Prime 230346407 :=
  lucasRow (root := 5) (factors := [(2, 1), (7639, 1), (15077, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7639, List.forall_mem_cons.mpr ⟨prime_15077, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_877 : Nat.Prime 877 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 1), (73, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_73, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_1394431 : Nat.Prime 1394431 :=
  lucasRow (root := 11) (factors := [(2, 1), (3, 1), (5, 1), (53, 1), (877, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_53, List.forall_mem_cons.mpr ⟨prime_877, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_231475547 : Nat.Prime 231475547 :=
  lucasRow (root := 2) (factors := [(2, 1), (83, 1), (1394431, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_83, List.forall_mem_cons.mpr ⟨prime_1394431, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_4051 : Nat.Prime 4051 :=
  lucasRow (root := 10) (factors := [(2, 1), (3, 4), (5, 2)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_232608421 : Nat.Prime 232608421 :=
  lucasRow (root := 6) (factors := [(2, 2), (3, 2), (5, 1), (11, 1), (29, 1), (4051, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_29, List.forall_mem_cons.mpr ⟨prime_4051, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_2909 : Nat.Prime 2909 :=
  lucasRow (root := 2) (factors := [(2, 2), (727, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_727, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_314173 : Nat.Prime 314173 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 3), (2909, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_2909, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_1256693 : Nat.Prime 1256693 :=
  lucasRow (root := 2) (factors := [(2, 2), (314173, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_314173, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_233744899 : Nat.Prime 233744899 :=
  lucasRow (root := 10) (factors := [(2, 1), (3, 1), (31, 1), (1256693, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_31, List.forall_mem_cons.mpr ⟨prime_1256693, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_389 : Nat.Prime 389 :=
  lucasRow (root := 2) (factors := [(2, 2), (97, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_97, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_324427 : Nat.Prime 324427 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 1), (139, 1), (389, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_139, List.forall_mem_cons.mpr ⟨prime_389, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_234885149 : Nat.Prime 234885149 :=
  lucasRow (root := 2) (factors := [(2, 2), (181, 1), (324427, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_181, List.forall_mem_cons.mpr ⟨prime_324427, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_524509 : Nat.Prime 524509 :=
  lucasRow (root := 13) (factors := [(2, 2), (3, 1), (109, 1), (401, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_109, List.forall_mem_cons.mpr ⟨prime_401, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_236029051 : Nat.Prime 236029051 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 2), (5, 2), (524509, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_524509, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_7905889 : Nat.Prime 7905889 :=
  lucasRow (root := 7) (factors := [(2, 5), (3, 2), (97, 1), (283, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_97, List.forall_mem_cons.mpr ⟨prime_283, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_237176671 : Nat.Prime 237176671 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (5, 1), (7905889, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_7905889, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_28867 : Nat.Prime 28867 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (17, 1), (283, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_cons.mpr ⟨prime_283, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_115469 : Nat.Prime 115469 :=
  lucasRow (root := 2) (factors := [(2, 2), (28867, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_28867, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_238328017 : Nat.Prime 238328017 :=
  lucasRow (root := 5) (factors := [(2, 4), (3, 1), (43, 1), (115469, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_43, List.forall_mem_cons.mpr ⟨prime_115469, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_2850989 : Nat.Prime 2850989 :=
  lucasRow (root := 2) (factors := [(2, 2), (7, 1), (19, 1), (23, 1), (233, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_cons.mpr ⟨prime_23, List.forall_mem_cons.mpr ⟨prime_233, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_239483077 : Nat.Prime 239483077 :=
  lucasRow (root := 6) (factors := [(2, 2), (3, 1), (7, 1), (2850989, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_2850989, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_1511 : Nat.Prime 1511 :=
  lucasRow (root := 11) (factors := [(2, 1), (5, 1), (151, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_151, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_1327 : Nat.Prime 1327 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (13, 1), (17, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_7963 : Nat.Prime 7963 :=
  lucasRow (root := 5) (factors := [(2, 1), (3, 1), (1327, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_1327, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_240641861 : Nat.Prime 240641861 :=
  lucasRow (root := 2) (factors := [(2, 2), (5, 1), (1511, 1), (7963, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_1511, List.forall_mem_cons.mpr ⟨prime_7963, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_241804399 : Nat.Prime 241804399 :=
  lucasRow (root := 7) (factors := [(2, 1), (3, 1), (11, 1), (37, 1), (83, 1), (1193, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_37, List.forall_mem_cons.mpr ⟨prime_83, List.forall_mem_cons.mpr ⟨prime_1193, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_10123777 : Nat.Prime 10123777 :=
  lucasRow (root := 7) (factors := [(2, 9), (3, 2), (13, 3)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_242970649 : Nat.Prime 242970649 :=
  lucasRow (root := 7) (factors := [(2, 3), (3, 1), (10123777, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_10123777, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_1459 : Nat.Prime 1459 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 6)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_40853 : Nat.Prime 40853 :=
  lucasRow (root := 2) (factors := [(2, 2), (7, 1), (1459, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_1459, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_81707 : Nat.Prime 81707 :=
  lucasRow (root := 2) (factors := [(2, 1), (40853, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_40853, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_1470727 : Nat.Prime 1470727 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 2), (81707, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_81707, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_244140683 : Nat.Prime 244140683 :=
  lucasRow (root := 2) (factors := [(2, 1), (83, 1), (1470727, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_83, List.forall_mem_cons.mpr ⟨prime_1470727, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_3227821 : Nat.Prime 3227821 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 1), (5, 1), (23, 1), (2339, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_23, List.forall_mem_cons.mpr ⟨prime_2339, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_245314397 : Nat.Prime 245314397 :=
  lucasRow (root := 3) (factors := [(2, 2), (19, 1), (3227821, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_cons.mpr ⟨prime_3227821, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_3793 : Nat.Prime 3793 :=
  lucasRow (root := 5) (factors := [(2, 4), (3, 1), (79, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_79, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_10831 : Nat.Prime 10831 :=
  lucasRow (root := 7) (factors := [(2, 1), (3, 1), (5, 1), (19, 2)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_246491899 : Nat.Prime 246491899 :=
  lucasRow (root := 10) (factors := [(2, 1), (3, 1), (3793, 1), (10831, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_3793, List.forall_mem_cons.mpr ⟨prime_10831, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_2113 : Nat.Prime 2113 :=
  lucasRow (root := 5) (factors := [(2, 6), (3, 1), (11, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_247673183 : Nat.Prime 247673183 :=
  lucasRow (root := 5) (factors := [(2, 1), (103, 1), (569, 1), (2113, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_103, List.forall_mem_cons.mpr ⟨prime_569, List.forall_mem_cons.mpr ⟨prime_2113, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_761 : Nat.Prime 761 :=
  lucasRow (root := 6) (factors := [(2, 3), (5, 1), (19, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_1523 : Nat.Prime 1523 :=
  lucasRow (root := 2) (factors := [(2, 1), (761, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_761, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_248858201 : Nat.Prime 248858201 :=
  lucasRow (root := 3) (factors := [(2, 3), (5, 2), (19, 1), (43, 1), (1523, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_cons.mpr ⟨prime_43, List.forall_mem_cons.mpr ⟨prime_1523, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_19801 : Nat.Prime 19801 :=
  lucasRow (root := 13) (factors := [(2, 3), (3, 2), (5, 2), (11, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_250047029 : Nat.Prime 250047029 :=
  lucasRow (root := 2) (factors := [(2, 2), (7, 1), (11, 1), (41, 1), (19801, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_41, List.forall_mem_cons.mpr ⟨prime_19801, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_36947 : Nat.Prime 36947 :=
  lucasRow (root := 2) (factors := [(2, 1), (7, 2), (13, 1), (29, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_29, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_251239601 : Nat.Prime 251239601 :=
  lucasRow (root := 3) (factors := [(2, 4), (5, 2), (17, 1), (36947, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_cons.mpr ⟨prime_36947, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_489217 : Nat.Prime 489217 :=
  lucasRow (root := 5) (factors := [(2, 8), (3, 1), (7, 2), (13, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_252435973 : Nat.Prime 252435973 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 1), (43, 1), (489217, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_43, List.forall_mem_cons.mpr ⟨prime_489217, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_2801 : Nat.Prime 2801 :=
  lucasRow (root := 3) (factors := [(2, 4), (5, 2), (7, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_253636153 : Nat.Prime 253636153 :=
  lucasRow (root := 5) (factors := [(2, 3), (3, 1), (7, 3), (11, 1), (2801, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_2801, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_4517 : Nat.Prime 4517 :=
  lucasRow (root := 2) (factors := [(2, 2), (1129, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_1129, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_1567 : Nat.Prime 1567 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 3), (29, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_29, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_9403 : Nat.Prime 9403 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (1567, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_1567, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_254840107 : Nat.Prime 254840107 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 1), (4517, 1), (9403, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_4517, List.forall_mem_cons.mpr ⟨prime_9403, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_1879 : Nat.Prime 1879 :=
  lucasRow (root := 6) (factors := [(2, 1), (3, 1), (313, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_313, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_785423 : Nat.Prime 785423 :=
  lucasRow (root := 5) (factors := [(2, 1), (11, 1), (19, 1), (1879, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_cons.mpr ⟨prime_1879, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_256047899 : Nat.Prime 256047899 :=
  lucasRow (root := 2) (factors := [(2, 1), (163, 1), (785423, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_163, List.forall_mem_cons.mpr ⟨prime_785423, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_28559 : Nat.Prime 28559 :=
  lucasRow (root := 11) (factors := [(2, 1), (109, 1), (131, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_109, List.forall_mem_cons.mpr ⟨prime_131, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_257259473 : Nat.Prime 257259473 :=
  lucasRow (root := 3) (factors := [(2, 4), (563, 1), (28559, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_563, List.forall_mem_cons.mpr ⟨prime_28559, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_16183 : Nat.Prime 16183 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 2), (29, 1), (31, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_29, List.forall_mem_cons.mpr ⟨prime_31, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_258474877 : Nat.Prime 258474877 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 1), (11, 3), (16183, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_16183, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_146389 : Nat.Prime 146389 :=
  lucasRow (root := 10) (factors := [(2, 2), (3, 1), (11, 1), (1109, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_1109, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_259694087 : Nat.Prime 259694087 :=
  lucasRow (root := 5) (factors := [(2, 1), (887, 1), (146389, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_887, List.forall_mem_cons.mpr ⟨prime_146389, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_260917121 : Nat.Prime 260917121 :=
  lucasRow (root := 3) (factors := [(2, 7), (5, 1), (19, 1), (43, 1), (499, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_cons.mpr ⟨prime_43, List.forall_mem_cons.mpr ⟨prime_499, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_4861 : Nat.Prime 4861 :=
  lucasRow (root := 11) (factors := [(2, 2), (3, 5), (5, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_262144009 : Nat.Prime 262144009 :=
  lucasRow (root := 17) (factors := [(2, 3), (3, 2), (7, 1), (107, 1), (4861, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_107, List.forall_mem_cons.mpr ⟨prime_4861, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_109831 : Nat.Prime 109831 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (5, 1), (7, 1), (523, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_523, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_263374739 : Nat.Prime 263374739 :=
  lucasRow (root := 2) (factors := [(2, 1), (11, 1), (109, 1), (109831, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_109, List.forall_mem_cons.mpr ⟨prime_109831, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_5849 : Nat.Prime 5849 :=
  lucasRow (root := 3) (factors := [(2, 3), (17, 1), (43, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_cons.mpr ⟨prime_43, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_456223 : Nat.Prime 456223 :=
  lucasRow (root := 5) (factors := [(2, 1), (3, 1), (13, 1), (5849, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_5849, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_264609341 : Nat.Prime 264609341 :=
  lucasRow (root := 2) (factors := [(2, 2), (5, 1), (29, 1), (456223, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_29, List.forall_mem_cons.mpr ⟨prime_456223, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_81749 : Nat.Prime 81749 :=
  lucasRow (root := 2) (factors := [(2, 2), (107, 1), (191, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_107, List.forall_mem_cons.mpr ⟨prime_191, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_265847749 : Nat.Prime 265847749 :=
  lucasRow (root := 6) (factors := [(2, 2), (3, 1), (271, 1), (81749, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_271, List.forall_mem_cons.mpr ⟨prime_81749, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_947 : Nat.Prime 947 :=
  lucasRow (root := 2) (factors := [(2, 1), (11, 1), (43, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_43, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_4549 : Nat.Prime 4549 :=
  lucasRow (root := 6) (factors := [(2, 2), (3, 1), (379, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_379, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_267089987 : Nat.Prime 267089987 :=
  lucasRow (root := 2) (factors := [(2, 1), (31, 1), (947, 1), (4549, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_31, List.forall_mem_cons.mpr ⟨prime_947, List.forall_mem_cons.mpr ⟨prime_4549, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_268336129 : Nat.Prime 268336129 :=
  lucasRow (root := 11) (factors := [(2, 10), (3, 1), (113, 1), (773, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_113, List.forall_mem_cons.mpr ⟨prime_773, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_269586173 : Nat.Prime 269586173 :=
  lucasRow (root := 2) (factors := [(2, 2), (47, 1), (179, 1), (8011, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_47, List.forall_mem_cons.mpr ⟨prime_179, List.forall_mem_cons.mpr ⟨prime_8011, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_67710007 : Nat.Prime 67710007 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 5), (7, 1), (13, 1), (1531, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_1531, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_270840029 : Nat.Prime 270840029 :=
  lucasRow (root := 2) (factors := [(2, 2), (67710007, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_67710007, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_3023309 : Nat.Prime 3023309 :=
  lucasRow (root := 2) (factors := [(2, 2), (29, 1), (67, 1), (389, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_29, List.forall_mem_cons.mpr ⟨prime_67, List.forall_mem_cons.mpr ⟨prime_389, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_272097811 : Nat.Prime 272097811 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 2), (5, 1), (3023309, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_3023309, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_5843 : Nat.Prime 5843 :=
  lucasRow (root := 2) (factors := [(2, 1), (23, 1), (127, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_23, List.forall_mem_cons.mpr ⟨prime_127, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_502499 : Nat.Prime 502499 :=
  lucasRow (root := 2) (factors := [(2, 1), (43, 1), (5843, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_43, List.forall_mem_cons.mpr ⟨prime_5843, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_136679729 : Nat.Prime 136679729 :=
  lucasRow (root := 3) (factors := [(2, 4), (17, 1), (502499, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_cons.mpr ⟨prime_502499, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_273359459 : Nat.Prime 273359459 :=
  lucasRow (root := 2) (factors := [(2, 1), (136679729, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_136679729, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_4513 : Nat.Prime 4513 :=
  lucasRow (root := 7) (factors := [(2, 5), (3, 1), (47, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_47, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_274625077 : Nat.Prime 274625077 :=
  lucasRow (root := 6) (factors := [(2, 2), (3, 1), (11, 1), (461, 1), (4513, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_461, List.forall_mem_cons.mpr ⟨prime_4513, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_14533 : Nat.Prime 14533 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 1), (7, 1), (173, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_173, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_275894473 : Nat.Prime 275894473 :=
  lucasRow (root := 5) (factors := [(2, 3), (3, 1), (7, 1), (113, 1), (14533, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_113, List.forall_mem_cons.mpr ⟨prime_14533, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_35317 : Nat.Prime 35317 :=
  lucasRow (root := 5) (factors := [(2, 2), (3, 4), (109, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_109, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_277167817 : Nat.Prime 277167817 :=
  lucasRow (root := 5) (factors := [(2, 3), (3, 2), (109, 1), (35317, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_109, List.forall_mem_cons.mpr ⟨prime_35317, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_2417 : Nat.Prime 2417 :=
  lucasRow (root := 3) (factors := [(2, 4), (151, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_151, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_48341 : Nat.Prime 48341 :=
  lucasRow (root := 3) (factors := [(2, 2), (5, 1), (2417, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_2417, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_290047 : Nat.Prime 290047 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (48341, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_48341, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_278445121 : Nat.Prime 278445121 :=
  lucasRow (root := 13) (factors := [(2, 6), (3, 1), (5, 1), (290047, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_290047, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_6343 : Nat.Prime 6343 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (7, 1), (151, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_151, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_279726301 : Nat.Prime 279726301 :=
  lucasRow (root := 11) (factors := [(2, 2), (3, 2), (5, 2), (7, 2), (6343, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_6343, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_659 : Nat.Prime 659 :=
  lucasRow (root := 2) (factors := [(2, 1), (7, 1), (47, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_47, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_454711 : Nat.Prime 454711 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (5, 1), (23, 1), (659, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_23, List.forall_mem_cons.mpr ⟨prime_659, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_281011399 : Nat.Prime 281011399 :=
  lucasRow (root := 6) (factors := [(2, 1), (3, 1), (103, 1), (454711, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_103, List.forall_mem_cons.mpr ⟨prime_454711, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_840179 : Nat.Prime 840179 :=
  lucasRow (root := 2) (factors := [(2, 1), (199, 1), (2111, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_199, List.forall_mem_cons.mpr ⟨prime_2111, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_1680359 : Nat.Prime 1680359 :=
  lucasRow (root := 7) (factors := [(2, 1), (840179, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_840179, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_3360719 : Nat.Prime 3360719 :=
  lucasRow (root := 13) (factors := [(2, 1), (1680359, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_1680359, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_6721439 : Nat.Prime 6721439 :=
  lucasRow (root := 7) (factors := [(2, 1), (3360719, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3360719, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_282300439 : Nat.Prime 282300439 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (7, 1), (6721439, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_6721439, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_31219 : Nat.Prime 31219 :=
  lucasRow (root := 10) (factors := [(2, 1), (3, 1), (11, 2), (43, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_43, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_283593397 : Nat.Prime 283593397 :=
  lucasRow (root := 11) (factors := [(2, 2), (3, 1), (757, 1), (31219, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_757, List.forall_mem_cons.mpr ⟨prime_31219, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_2767 : Nat.Prime 2767 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (461, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_461, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_284890321 : Nat.Prime 284890321 :=
  lucasRow (root := 19) (factors := [(2, 4), (3, 2), (5, 1), (11, 1), (13, 1), (2767, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_2767, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_286191203 : Nat.Prime 286191203 :=
  lucasRow (root := 2) (factors := [(2, 1), (11, 1), (53, 1), (71, 1), (3457, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_53, List.forall_mem_cons.mpr ⟨prime_71, List.forall_mem_cons.mpr ⟨prime_3457, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_7986001 : Nat.Prime 7986001 :=
  lucasRow (root := 23) (factors := [(2, 4), (3, 1), (5, 3), (11, 3)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_47916007 : Nat.Prime 47916007 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (7986001, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7986001, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_287496043 : Nat.Prime 287496043 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 1), (47916007, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_47916007, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_953 : Nat.Prime 953 :=
  lucasRow (root := 3) (factors := [(2, 3), (7, 1), (17, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_5348237 : Nat.Prime 5348237 :=
  lucasRow (root := 2) (factors := [(2, 2), (23, 1), (61, 1), (953, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_23, List.forall_mem_cons.mpr ⟨prime_61, List.forall_mem_cons.mpr ⟨prime_953, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_288804799 : Nat.Prime 288804799 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 3), (5348237, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5348237, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_71317 : Nat.Prime 71317 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 2), (7, 1), (283, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_283, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_290117557 : Nat.Prime 290117557 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 2), (113, 1), (71317, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_113, List.forall_mem_cons.mpr ⟨prime_71317, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_291434251 : Nat.Prime 291434251 :=
  lucasRow (root := 15) (factors := [(2, 1), (3, 1), (5, 3), (73, 1), (5323, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_73, List.forall_mem_cons.mpr ⟨prime_5323, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_5233 : Nat.Prime 5233 :=
  lucasRow (root := 10) (factors := [(2, 4), (3, 1), (109, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_109, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_292754953 : Nat.Prime 292754953 :=
  lucasRow (root := 5) (factors := [(2, 3), (3, 3), (7, 1), (37, 1), (5233, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_37, List.forall_mem_cons.mpr ⟨prime_5233, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_1429 : Nat.Prime 1429 :=
  lucasRow (root := 6) (factors := [(2, 2), (3, 1), (7, 1), (17, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_294079627 : Nat.Prime 294079627 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 3), (37, 1), (103, 1), (1429, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_37, List.forall_mem_cons.mpr ⟨prime_103, List.forall_mem_cons.mpr ⟨prime_1429, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_143263 : Nat.Prime 143263 :=
  lucasRow (root := 29) (factors := [(2, 1), (3, 3), (7, 1), (379, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_379, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_295408307 : Nat.Prime 295408307 :=
  lucasRow (root := 2) (factors := [(2, 1), (1031, 1), (143263, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_1031, List.forall_mem_cons.mpr ⟨prime_143263, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_45751 : Nat.Prime 45751 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (5, 3), (61, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_61, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_296740987 : Nat.Prime 296740987 :=
  lucasRow (root := 5) (factors := [(2, 1), (3, 1), (23, 1), (47, 1), (45751, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_23, List.forall_mem_cons.mpr ⟨prime_47, List.forall_mem_cons.mpr ⟨prime_45751, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_15889 : Nat.Prime 15889 :=
  lucasRow (root := 21) (factors := [(2, 4), (3, 1), (331, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_331, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_298077641 : Nat.Prime 298077641 :=
  lucasRow (root := 3) (factors := [(2, 3), (5, 1), (7, 1), (67, 1), (15889, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_67, List.forall_mem_cons.mpr ⟨prime_15889, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_299418337 : Nat.Prime 299418337 :=
  lucasRow (root := 10) (factors := [(2, 5), (3, 3), (7, 1), (31, 1), (1597, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_31, List.forall_mem_cons.mpr ⟨prime_1597, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_300763007 : Nat.Prime 300763007 :=
  lucasRow (root := 5) (factors := [(2, 1), (383, 1), (431, 1), (911, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_383, List.forall_mem_cons.mpr ⟨prime_431, List.forall_mem_cons.mpr ⟨prime_911, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_3283823 : Nat.Prime 3283823 :=
  lucasRow (root := 5) (factors := [(2, 1), (17, 1), (59, 1), (1637, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_cons.mpr ⟨prime_59, List.forall_mem_cons.mpr ⟨prime_1637, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_302111717 : Nat.Prime 302111717 :=
  lucasRow (root := 2) (factors := [(2, 2), (23, 1), (3283823, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_23, List.forall_mem_cons.mpr ⟨prime_3283823, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_1307 : Nat.Prime 1307 :=
  lucasRow (root := 2) (factors := [(2, 1), (653, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_653, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_29023 : Nat.Prime 29023 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (7, 1), (691, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_691, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_303464489 : Nat.Prime 303464489 :=
  lucasRow (root := 3) (factors := [(2, 3), (1307, 1), (29023, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_1307, List.forall_mem_cons.mpr ⟨prime_29023, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_7019 : Nat.Prime 7019 :=
  lucasRow (root := 2) (factors := [(2, 1), (11, 2), (29, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_29, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_3242779 : Nat.Prime 3242779 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 1), (7, 1), (11, 1), (7019, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_7019, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_304821227 : Nat.Prime 304821227 :=
  lucasRow (root := 5) (factors := [(2, 1), (47, 1), (3242779, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_47, List.forall_mem_cons.mpr ⟨prime_3242779, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_8317 : Nat.Prime 8317 :=
  lucasRow (root := 6) (factors := [(2, 2), (3, 3), (7, 1), (11, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_306182039 : Nat.Prime 306182039 :=
  lucasRow (root := 7) (factors := [(2, 1), (79, 1), (233, 1), (8317, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_79, List.forall_mem_cons.mpr ⟨prime_233, List.forall_mem_cons.mpr ⟨prime_8317, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_2281 : Nat.Prime 2281 :=
  lucasRow (root := 7) (factors := [(2, 3), (3, 1), (5, 1), (19, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_13687 : Nat.Prime 13687 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (2281, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_2281, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_307546891 : Nat.Prime 307546891 :=
  lucasRow (root := 11) (factors := [(2, 1), (3, 1), (5, 1), (7, 1), (107, 1), (13687, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_107, List.forall_mem_cons.mpr ⟨prime_13687, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_5903 : Nat.Prime 5903 :=
  lucasRow (root := 5) (factors := [(2, 1), (13, 1), (227, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_227, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_308915797 : Nat.Prime 308915797 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 1), (7, 2), (89, 1), (5903, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_89, List.forall_mem_cons.mpr ⟨prime_5903, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_1259 : Nat.Prime 1259 :=
  lucasRow (root := 2) (factors := [(2, 1), (17, 1), (37, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_cons.mpr ⟨prime_37, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_475903 : Nat.Prime 475903 :=
  lucasRow (root := 6) (factors := [(2, 1), (3, 3), (7, 1), (1259, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_1259, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_310288757 : Nat.Prime 310288757 :=
  lucasRow (root := 2) (factors := [(2, 2), (163, 1), (475903, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_163, List.forall_mem_cons.mpr ⟨prime_475903, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_297391 : Nat.Prime 297391 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (5, 1), (23, 1), (431, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_23, List.forall_mem_cons.mpr ⟨prime_431, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_311665769 : Nat.Prime 311665769 :=
  lucasRow (root := 3) (factors := [(2, 3), (131, 1), (297391, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_131, List.forall_mem_cons.mpr ⟨prime_297391, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_141907 : Nat.Prime 141907 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 1), (67, 1), (353, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_67, List.forall_mem_cons.mpr ⟨prime_353, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_313046843 : Nat.Prime 313046843 :=
  lucasRow (root := 2) (factors := [(2, 1), (1103, 1), (141907, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_1103, List.forall_mem_cons.mpr ⟨prime_141907, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_314432009 : Nat.Prime 314432009 :=
  lucasRow (root := 3) (factors := [(2, 3), (11, 1), (31, 1), (79, 1), (1459, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_31, List.forall_mem_cons.mpr ⟨prime_79, List.forall_mem_cons.mpr ⟨prime_1459, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_315821251 : Nat.Prime 315821251 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 2), (5, 4), (67, 1), (419, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_67, List.forall_mem_cons.mpr ⟨prime_419, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_10573819 : Nat.Prime 10573819 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (41, 1), (53, 1), (811, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_41, List.forall_mem_cons.mpr ⟨prime_53, List.forall_mem_cons.mpr ⟨prime_811, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_317214571 : Nat.Prime 317214571 :=
  lucasRow (root := 7) (factors := [(2, 1), (3, 1), (5, 1), (10573819, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_10573819, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_155269 : Nat.Prime 155269 :=
  lucasRow (root := 6) (factors := [(2, 2), (3, 2), (19, 1), (227, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_cons.mpr ⟨prime_227, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_318611989 : Nat.Prime 318611989 :=
  lucasRow (root := 6) (factors := [(2, 2), (3, 3), (19, 1), (155269, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_cons.mpr ⟨prime_155269, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_4706081 : Nat.Prime 4706081 :=
  lucasRow (root := 3) (factors := [(2, 5), (5, 1), (67, 1), (439, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_67, List.forall_mem_cons.mpr ⟨prime_439, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_320013509 : Nat.Prime 320013509 :=
  lucasRow (root := 2) (factors := [(2, 2), (17, 1), (4706081, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_cons.mpr ⟨prime_4706081, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_723917 : Nat.Prime 723917 :=
  lucasRow (root := 2) (factors := [(2, 2), (71, 1), (2549, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_71, List.forall_mem_cons.mpr ⟨prime_2549, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_321419149 : Nat.Prime 321419149 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 1), (37, 1), (723917, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_37, List.forall_mem_cons.mpr ⟨prime_723917, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_40093 : Nat.Prime 40093 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 1), (13, 1), (257, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_257, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_14674039 : Nat.Prime 14674039 :=
  lucasRow (root := 15) (factors := [(2, 1), (3, 1), (61, 1), (40093, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_61, List.forall_mem_cons.mpr ⟨prime_40093, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_322828859 : Nat.Prime 322828859 :=
  lucasRow (root := 2) (factors := [(2, 1), (11, 1), (14674039, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_14674039, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_324242749 : Nat.Prime 324242749 :=
  lucasRow (root := 6) (factors := [(2, 2), (3, 2), (67, 1), (179, 1), (751, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_67, List.forall_mem_cons.mpr ⟨prime_179, List.forall_mem_cons.mpr ⟨prime_751, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_3876913 : Nat.Prime 3876913 :=
  lucasRow (root := 5) (factors := [(2, 4), (3, 2), (13, 1), (19, 1), (109, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_cons.mpr ⟨prime_109, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_325660693 : Nat.Prime 325660693 :=
  lucasRow (root := 5) (factors := [(2, 2), (3, 1), (7, 1), (3876913, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_3876913, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_2267 : Nat.Prime 2267 :=
  lucasRow (root := 2) (factors := [(2, 1), (11, 1), (103, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_103, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_3607 : Nat.Prime 3607 :=
  lucasRow (root := 5) (factors := [(2, 1), (3, 1), (601, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_601, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_16354139 : Nat.Prime 16354139 :=
  lucasRow (root := 2) (factors := [(2, 1), (2267, 1), (3607, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_2267, List.forall_mem_cons.mpr ⟨prime_3607, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_327082781 : Nat.Prime 327082781 :=
  lucasRow (root := 2) (factors := [(2, 2), (5, 1), (16354139, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_16354139, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_231019 : Nat.Prime 231019 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 1), (139, 1), (277, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_139, List.forall_mem_cons.mpr ⟨prime_277, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_328509019 : Nat.Prime 328509019 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 2), (79, 1), (231019, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_79, List.forall_mem_cons.mpr ⟨prime_231019, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_329939381 : Nat.Prime 329939381 :=
  lucasRow (root := 2) (factors := [(2, 2), (5, 1), (29, 1), (619, 1), (919, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_29, List.forall_mem_cons.mpr ⟨prime_619, List.forall_mem_cons.mpr ⟨prime_919, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_808229 : Nat.Prime 808229 :=
  lucasRow (root := 2) (factors := [(2, 2), (37, 1), (43, 1), (127, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_37, List.forall_mem_cons.mpr ⟨prime_43, List.forall_mem_cons.mpr ⟨prime_127, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_331373891 : Nat.Prime 331373891 :=
  lucasRow (root := 2) (factors := [(2, 1), (5, 1), (41, 1), (808229, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_41, List.forall_mem_cons.mpr ⟨prime_808229, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_491 : Nat.Prime 491 :=
  lucasRow (root := 2) (factors := [(2, 1), (5, 1), (7, 2)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_37657 : Nat.Prime 37657 :=
  lucasRow (root := 5) (factors := [(2, 3), (3, 2), (523, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_523, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_332812567 : Nat.Prime 332812567 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 2), (491, 1), (37657, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_491, List.forall_mem_cons.mpr ⟨prime_37657, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_1571 : Nat.Prime 1571 :=
  lucasRow (root := 2) (factors := [(2, 1), (5, 1), (157, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_157, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_35461 : Nat.Prime 35461 :=
  lucasRow (root := 6) (factors := [(2, 2), (3, 2), (5, 1), (197, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_197, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_334255387 : Nat.Prime 334255387 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 1), (1571, 1), (35461, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_1571, List.forall_mem_cons.mpr ⟨prime_35461, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_1661893 : Nat.Prime 1661893 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 1), (19, 1), (37, 1), (197, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_cons.mpr ⟨prime_37, List.forall_mem_cons.mpr ⟨prime_197, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_335702387 : Nat.Prime 335702387 :=
  lucasRow (root := 2) (factors := [(2, 1), (101, 1), (1661893, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_101, List.forall_mem_cons.mpr ⟨prime_1661893, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_1277 : Nat.Prime 1277 :=
  lucasRow (root := 2) (factors := [(2, 2), (11, 1), (29, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_29, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_337153541 : Nat.Prime 337153541 :=
  lucasRow (root := 2) (factors := [(2, 2), (5, 1), (43, 1), (307, 1), (1277, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_43, List.forall_mem_cons.mpr ⟨prime_307, List.forall_mem_cons.mpr ⟨prime_1277, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_157933 : Nat.Prime 157933 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 2), (41, 1), (107, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_41, List.forall_mem_cons.mpr ⟨prime_107, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_631733 : Nat.Prime 631733 :=
  lucasRow (root := 2) (factors := [(2, 2), (157933, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_157933, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_338608889 : Nat.Prime 338608889 :=
  lucasRow (root := 3) (factors := [(2, 3), (67, 1), (631733, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_67, List.forall_mem_cons.mpr ⟨prime_631733, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_2143 : Nat.Prime 2143 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 2), (7, 1), (17, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_28339033 : Nat.Prime 28339033 :=
  lucasRow (root := 15) (factors := [(2, 3), (3, 1), (19, 1), (29, 1), (2143, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_cons.mpr ⟨prime_29, List.forall_mem_cons.mpr ⟨prime_2143, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_340068397 : Nat.Prime 340068397 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 1), (28339033, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_28339033, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_56941 : Nat.Prime 56941 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 1), (5, 1), (13, 1), (73, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_73, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_341532119 : Nat.Prime 341532119 :=
  lucasRow (root := 11) (factors := [(2, 1), (2999, 1), (56941, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_2999, List.forall_mem_cons.mpr ⟨prime_56941, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_41911 : Nat.Prime 41911 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (5, 1), (11, 1), (127, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_127, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_922043 : Nat.Prime 922043 :=
  lucasRow (root := 2) (factors := [(2, 1), (11, 1), (41911, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_41911, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_57166667 : Nat.Prime 57166667 :=
  lucasRow (root := 2) (factors := [(2, 1), (31, 1), (922043, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_31, List.forall_mem_cons.mpr ⟨prime_922043, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_343000003 : Nat.Prime 343000003 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 1), (57166667, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_57166667, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_163567 : Nat.Prime 163567 :=
  lucasRow (root := 17) (factors := [(2, 1), (3, 3), (13, 1), (233, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_233, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_344472103 : Nat.Prime 344472103 :=
  lucasRow (root := 29) (factors := [(2, 1), (3, 4), (13, 1), (163567, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_163567, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_7459 : Nat.Prime 7459 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 1), (11, 1), (113, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_113, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_34594843 : Nat.Prime 34594843 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (773, 1), (7459, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_773, List.forall_mem_cons.mpr ⟨prime_7459, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_345948431 : Nat.Prime 345948431 :=
  lucasRow (root := 11) (factors := [(2, 1), (5, 1), (34594843, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_34594843, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_21433 : Nat.Prime 21433 :=
  lucasRow (root := 5) (factors := [(2, 3), (3, 1), (19, 1), (47, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_cons.mpr ⟨prime_47, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_347428931 : Nat.Prime 347428931 :=
  lucasRow (root := 6) (factors := [(2, 1), (5, 1), (1621, 1), (21433, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_1621, List.forall_mem_cons.mpr ⟨prime_21433, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_123553 : Nat.Prime 123553 :=
  lucasRow (root := 5) (factors := [(2, 5), (3, 3), (11, 1), (13, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_348913673 : Nat.Prime 348913673 :=
  lucasRow (root := 3) (factors := [(2, 3), (353, 1), (123553, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_353, List.forall_mem_cons.mpr ⟨prime_123553, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_21851 : Nat.Prime 21851 :=
  lucasRow (root := 6) (factors := [(2, 1), (5, 2), (19, 1), (23, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_cons.mpr ⟨prime_23, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_175201319 : Nat.Prime 175201319 :=
  lucasRow (root := 13) (factors := [(2, 1), (19, 1), (211, 1), (21851, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_cons.mpr ⟨prime_211, List.forall_mem_cons.mpr ⟨prime_21851, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_350402639 : Nat.Prime 350402639 :=
  lucasRow (root := 11) (factors := [(2, 1), (175201319, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_175201319, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_9601 : Nat.Prime 9601 :=
  lucasRow (root := 13) (factors := [(2, 7), (3, 1), (5, 2)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_351895853 : Nat.Prime 351895853 :=
  lucasRow (root := 2) (factors := [(2, 2), (7, 2), (11, 1), (17, 1), (9601, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_cons.mpr ⟨prime_9601, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_9816481 : Nat.Prime 9816481 :=
  lucasRow (root := 7) (factors := [(2, 5), (3, 2), (5, 1), (17, 1), (401, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_cons.mpr ⟨prime_401, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_353393317 : Nat.Prime 353393317 :=
  lucasRow (root := 11) (factors := [(2, 2), (3, 2), (9816481, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_9816481, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_354894923 : Nat.Prime 354894923 :=
  lucasRow (root := 2) (factors := [(2, 1), (23, 1), (1597, 1), (4831, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_23, List.forall_mem_cons.mpr ⟨prime_1597, List.forall_mem_cons.mpr ⟨prime_4831, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_5591 : Nat.Prime 5591 :=
  lucasRow (root := 11) (factors := [(2, 1), (5, 1), (13, 1), (43, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_43, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_44729 : Nat.Prime 44729 :=
  lucasRow (root := 3) (factors := [(2, 3), (5591, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5591, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_2146993 : Nat.Prime 2146993 :=
  lucasRow (root := 5) (factors := [(2, 4), (3, 1), (44729, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_44729, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_356400839 : Nat.Prime 356400839 :=
  lucasRow (root := 7) (factors := [(2, 1), (83, 1), (2146993, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_83, List.forall_mem_cons.mpr ⟨prime_2146993, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_357911033 : Nat.Prime 357911033 :=
  lucasRow (root := 3) (factors := [(2, 3), (44738879, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_44738879, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_22691 : Nat.Prime 22691 :=
  lucasRow (root := 2) (factors := [(2, 1), (5, 1), (2269, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_2269, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_59904241 : Nat.Prime 59904241 :=
  lucasRow (root := 26) (factors := [(2, 4), (3, 1), (5, 1), (11, 1), (22691, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_22691, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_359425447 : Nat.Prime 359425447 :=
  lucasRow (root := 5) (factors := [(2, 1), (3, 1), (59904241, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_59904241, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_12031471 : Nat.Prime 12031471 :=
  lucasRow (root := 7) (factors := [(2, 1), (3, 3), (5, 1), (11, 1), (4051, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_4051, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_360944131 : Nat.Prime 360944131 :=
  lucasRow (root := 7) (factors := [(2, 1), (3, 1), (5, 1), (12031471, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_12031471, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_225977 : Nat.Prime 225977 :=
  lucasRow (root := 3) (factors := [(2, 3), (47, 1), (601, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_47, List.forall_mem_cons.mpr ⟨prime_601, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_362467109 : Nat.Prime 362467109 :=
  lucasRow (root := 2) (factors := [(2, 2), (401, 1), (225977, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_401, List.forall_mem_cons.mpr ⟨prime_225977, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_90998587 : Nat.Prime 90998587 :=
  lucasRow (root := 11) (factors := [(2, 1), (3, 3), (7, 3), (17, 3)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_363994349 : Nat.Prime 363994349 :=
  lucasRow (root := 2) (factors := [(2, 2), (90998587, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_90998587, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_182762939 : Nat.Prime 182762939 :=
  lucasRow (root := 2) (factors := [(2, 1), (19, 1), (97, 1), (179, 1), (277, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_cons.mpr ⟨prime_97, List.forall_mem_cons.mpr ⟨prime_179, List.forall_mem_cons.mpr ⟨prime_277, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_365525879 : Nat.Prime 365525879 :=
  lucasRow (root := 11) (factors := [(2, 1), (182762939, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_182762939, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_367061701 : Nat.Prime 367061701 :=
  lucasRow (root := 6) (factors := [(2, 2), (3, 1), (5, 2), (29, 1), (31, 1), (1361, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_29, List.forall_mem_cons.mpr ⟨prime_31, List.forall_mem_cons.mpr ⟨prime_1361, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_368601817 : Nat.Prime 368601817 :=
  lucasRow (root := 19) (factors := [(2, 3), (3, 1), (11, 4), (1049, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_1049, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_42841 : Nat.Prime 42841 :=
  lucasRow (root := 23) (factors := [(2, 3), (3, 2), (5, 1), (7, 1), (17, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_370146241 : Nat.Prime 370146241 :=
  lucasRow (root := 14) (factors := [(2, 6), (3, 3), (5, 1), (42841, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_42841, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_14437 : Nat.Prime 14437 :=
  lucasRow (root := 5) (factors := [(2, 2), (3, 2), (401, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_401, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_371695003 : Nat.Prime 371695003 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 1), (7, 1), (613, 1), (14437, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_613, List.forall_mem_cons.mpr ⟨prime_14437, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_2069 : Nat.Prime 2069 :=
  lucasRow (root := 2) (factors := [(2, 2), (11, 1), (47, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_47, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_910361 : Nat.Prime 910361 :=
  lucasRow (root := 3) (factors := [(2, 3), (5, 1), (11, 1), (2069, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_2069, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_373248011 : Nat.Prime 373248011 :=
  lucasRow (root := 2) (factors := [(2, 1), (5, 1), (41, 1), (910361, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_41, List.forall_mem_cons.mpr ⟨prime_910361, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_32117 : Nat.Prime 32117 :=
  lucasRow (root := 2) (factors := [(2, 2), (7, 1), (31, 1), (37, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_31, List.forall_mem_cons.mpr ⟨prime_37, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_374805391 : Nat.Prime 374805391 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (5, 1), (389, 1), (32117, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_389, List.forall_mem_cons.mpr ⟨prime_32117, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_31363921 : Nat.Prime 31363921 :=
  lucasRow (root := 11) (factors := [(2, 4), (3, 2), (5, 1), (7, 3), (127, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_127, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_376367053 : Nat.Prime 376367053 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 1), (31363921, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_31363921, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_2753 : Nat.Prime 2753 :=
  lucasRow (root := 3) (factors := [(2, 6), (43, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_43, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_302831 : Nat.Prime 302831 :=
  lucasRow (root := 7) (factors := [(2, 1), (5, 1), (11, 1), (2753, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_2753, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_94483273 : Nat.Prime 94483273 :=
  lucasRow (root := 7) (factors := [(2, 3), (3, 1), (13, 1), (302831, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_302831, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_377933093 : Nat.Prime 377933093 :=
  lucasRow (root := 2) (factors := [(2, 2), (94483273, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_94483273, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_8629 : Nat.Prime 8629 :=
  lucasRow (root := 6) (factors := [(2, 2), (3, 1), (719, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_719, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_37950343 : Nat.Prime 37950343 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (733, 1), (8629, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_733, List.forall_mem_cons.mpr ⟨prime_8629, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_379503431 : Nat.Prime 379503431 :=
  lucasRow (root := 13) (factors := [(2, 1), (5, 1), (37950343, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_37950343, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_381078127 : Nat.Prime 381078127 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 2), (11, 2), (13, 1), (43, 1), (313, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_43, List.forall_mem_cons.mpr ⟨prime_313, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_2473 : Nat.Prime 2473 :=
  lucasRow (root := 5) (factors := [(2, 3), (3, 1), (103, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_103, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_382657183 : Nat.Prime 382657183 :=
  lucasRow (root := 5) (factors := [(2, 1), (3, 1), (17, 1), (37, 1), (41, 1), (2473, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_cons.mpr ⟨prime_37, List.forall_mem_cons.mpr ⟨prime_41, List.forall_mem_cons.mpr ⟨prime_2473, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_159701 : Nat.Prime 159701 :=
  lucasRow (root := 2) (factors := [(2, 2), (5, 2), (1597, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_1597, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_384240607 : Nat.Prime 384240607 :=
  lucasRow (root := 6) (factors := [(2, 1), (3, 1), (401, 1), (159701, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_401, List.forall_mem_cons.mpr ⟨prime_159701, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_4651 : Nat.Prime 4651 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (5, 2), (31, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_31, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_385828357 : Nat.Prime 385828357 :=
  lucasRow (root := 6) (factors := [(2, 2), (3, 1), (31, 1), (223, 1), (4651, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_31, List.forall_mem_cons.mpr ⟨prime_223, List.forall_mem_cons.mpr ⟨prime_4651, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_21523361 : Nat.Prime 21523361 :=
  lucasRow (root := 6) (factors := [(2, 5), (5, 1), (17, 1), (41, 1), (193, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_cons.mpr ⟨prime_41, List.forall_mem_cons.mpr ⟨prime_193, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_387420499 : Nat.Prime 387420499 :=
  lucasRow (root := 11) (factors := [(2, 1), (3, 2), (21523361, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_21523361, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_2957 : Nat.Prime 2957 :=
  lucasRow (root := 2) (factors := [(2, 2), (739, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_739, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_9397 : Nat.Prime 9397 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 4), (29, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_29, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_389017007 : Nat.Prime 389017007 :=
  lucasRow (root := 7) (factors := [(2, 1), (7, 1), (2957, 1), (9397, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_2957, List.forall_mem_cons.mpr ⟨prime_9397, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_8741 : Nat.Prime 8741 :=
  lucasRow (root := 2) (factors := [(2, 2), (5, 1), (19, 1), (23, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_cons.mpr ⟨prime_23, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_3426473 : Nat.Prime 3426473 :=
  lucasRow (root := 3) (factors := [(2, 3), (7, 2), (8741, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_8741, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_390617923 : Nat.Prime 390617923 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (19, 1), (3426473, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_cons.mpr ⟨prime_3426473, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_16342633 : Nat.Prime 16342633 :=
  lucasRow (root := 7) (factors := [(2, 3), (3, 2), (61, 3)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_61, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_98055799 : Nat.Prime 98055799 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (16342633, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_16342633, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_392223197 : Nat.Prime 392223197 :=
  lucasRow (root := 2) (factors := [(2, 2), (98055799, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_98055799, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_393832843 : Nat.Prime 393832843 :=
  lucasRow (root := 5) (factors := [(2, 1), (3, 1), (13, 1), (83, 1), (127, 1), (479, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_83, List.forall_mem_cons.mpr ⟨prime_127, List.forall_mem_cons.mpr ⟨prime_479, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_197723453 : Nat.Prime 197723453 :=
  lucasRow (root := 2) (factors := [(2, 2), (367, 3)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_367, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_395446907 : Nat.Prime 395446907 :=
  lucasRow (root := 2) (factors := [(2, 1), (197723453, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_197723453, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_16544393 : Nat.Prime 16544393 :=
  lucasRow (root := 3) (factors := [(2, 3), (607, 1), (3407, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_607, List.forall_mem_cons.mpr ⟨prime_3407, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_397065433 : Nat.Prime 397065433 :=
  lucasRow (root := 5) (factors := [(2, 3), (3, 1), (16544393, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_16544393, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_11149 : Nat.Prime 11149 :=
  lucasRow (root := 10) (factors := [(2, 2), (3, 1), (929, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_929, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_13289609 : Nat.Prime 13289609 :=
  lucasRow (root := 3) (factors := [(2, 3), (149, 1), (11149, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_149, List.forall_mem_cons.mpr ⟨prime_11149, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_398688271 : Nat.Prime 398688271 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (5, 1), (13289609, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_13289609, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_1993 : Nat.Prime 1993 :=
  lucasRow (root := 5) (factors := [(2, 3), (3, 1), (83, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_83, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_11959 : Nat.Prime 11959 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (1993, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_1993, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_400315567 : Nat.Prime 400315567 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (7, 1), (797, 1), (11959, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_797, List.forall_mem_cons.mpr ⟨prime_11959, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_5209 : Nat.Prime 5209 :=
  lucasRow (root := 17) (factors := [(2, 3), (3, 1), (7, 1), (31, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_31, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_401947277 : Nat.Prime 401947277 :=
  lucasRow (root := 2) (factors := [(2, 2), (101, 1), (191, 1), (5209, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_101, List.forall_mem_cons.mpr ⟨prime_191, List.forall_mem_cons.mpr ⟨prime_5209, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_463889 : Nat.Prime 463889 :=
  lucasRow (root := 3) (factors := [(2, 4), (79, 1), (367, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_79, List.forall_mem_cons.mpr ⟨prime_367, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_403583431 : Nat.Prime 403583431 :=
  lucasRow (root := 15) (factors := [(2, 1), (3, 1), (5, 1), (29, 1), (463889, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_29, List.forall_mem_cons.mpr ⟨prime_463889, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_3877 : Nat.Prime 3877 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 1), (17, 1), (19, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_405224041 : Nat.Prime 405224041 :=
  lucasRow (root := 11) (factors := [(2, 3), (3, 1), (5, 1), (13, 1), (67, 1), (3877, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_67, List.forall_mem_cons.mpr ⟨prime_3877, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_753461 : Nat.Prime 753461 :=
  lucasRow (root := 2) (factors := [(2, 2), (5, 1), (101, 1), (373, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_101, List.forall_mem_cons.mpr ⟨prime_373, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_4520767 : Nat.Prime 4520767 :=
  lucasRow (root := 6) (factors := [(2, 1), (3, 1), (753461, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_753461, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_406869031 : Nat.Prime 406869031 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 2), (5, 1), (4520767, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_4520767, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_70313 : Nat.Prime 70313 :=
  lucasRow (root := 3) (factors := [(2, 3), (11, 1), (17, 1), (47, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_cons.mpr ⟨prime_47, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_408518531 : Nat.Prime 408518531 :=
  lucasRow (root := 6) (factors := [(2, 1), (5, 1), (7, 1), (83, 1), (70313, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_83, List.forall_mem_cons.mpr ⟨prime_70313, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_3539 : Nat.Prime 3539 :=
  lucasRow (root := 2) (factors := [(2, 1), (29, 1), (61, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_29, List.forall_mem_cons.mpr ⟨prime_61, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_176951 : Nat.Prime 176951 :=
  lucasRow (root := 11) (factors := [(2, 1), (5, 2), (3539, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_3539, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_410172419 : Nat.Prime 410172419 :=
  lucasRow (root := 6) (factors := [(2, 1), (19, 1), (61, 1), (176951, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_cons.mpr ⟨prime_61, List.forall_mem_cons.mpr ⟨prime_176951, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_213827 : Nat.Prime 213827 :=
  lucasRow (root := 2) (factors := [(2, 1), (17, 1), (19, 1), (331, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_cons.mpr ⟨prime_331, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_411830803 : Nat.Prime 411830803 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 2), (107, 1), (213827, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_107, List.forall_mem_cons.mpr ⟨prime_213827, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_3797 : Nat.Prime 3797 :=
  lucasRow (root := 2) (factors := [(2, 2), (13, 1), (73, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_73, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_1253011 : Nat.Prime 1253011 :=
  lucasRow (root := 7) (factors := [(2, 1), (3, 1), (5, 1), (11, 1), (3797, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_3797, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_413493631 : Nat.Prime 413493631 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (5, 1), (11, 1), (1253011, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_1253011, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_4493 : Nat.Prime 4493 :=
  lucasRow (root := 2) (factors := [(2, 2), (1123, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_1123, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_53917 : Nat.Prime 53917 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 1), (4493, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_4493, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_8303219 : Nat.Prime 8303219 :=
  lucasRow (root := 2) (factors := [(2, 1), (7, 1), (11, 1), (53917, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_53917, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_415160951 : Nat.Prime 415160951 :=
  lucasRow (root := 14) (factors := [(2, 1), (5, 2), (8303219, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_8303219, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_853 : Nat.Prime 853 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 1), (71, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_71, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_3413 : Nat.Prime 3413 :=
  lucasRow (root := 2) (factors := [(2, 2), (853, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_853, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_6827 : Nat.Prime 6827 :=
  lucasRow (root := 2) (factors := [(2, 1), (3413, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3413, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_122887 : Nat.Prime 122887 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 2), (6827, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_6827, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_13026023 : Nat.Prime 13026023 :=
  lucasRow (root := 5) (factors := [(2, 1), (53, 1), (122887, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_53, List.forall_mem_cons.mpr ⟨prime_122887, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_416832737 : Nat.Prime 416832737 :=
  lucasRow (root := 3) (factors := [(2, 5), (13026023, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_13026023, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_5655527 : Nat.Prime 5655527 :=
  lucasRow (root := 5) (factors := [(2, 1), (17, 1), (181, 1), (919, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_cons.mpr ⟨prime_181, List.forall_mem_cons.mpr ⟨prime_919, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_418508999 : Nat.Prime 418508999 :=
  lucasRow (root := 31) (factors := [(2, 1), (37, 1), (5655527, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_37, List.forall_mem_cons.mpr ⟨prime_5655527, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_420189761 : Nat.Prime 420189761 :=
  lucasRow (root := 6) (factors := [(2, 6), (5, 1), (23, 1), (37, 1), (1543, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_23, List.forall_mem_cons.mpr ⟨prime_37, List.forall_mem_cons.mpr ⟨prime_1543, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_1237 : Nat.Prime 1237 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 1), (103, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_103, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_49481 : Nat.Prime 49481 :=
  lucasRow (root := 3) (factors := [(2, 3), (5, 1), (1237, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_1237, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_421875007 : Nat.Prime 421875007 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (7, 2), (29, 1), (49481, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_29, List.forall_mem_cons.mpr ⟨prime_49481, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_1549 : Nat.Prime 1549 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 2), (43, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_43, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_11393 : Nat.Prime 11393 :=
  lucasRow (root := 3) (factors := [(2, 7), (89, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_89, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_22787 : Nat.Prime 22787 :=
  lucasRow (root := 2) (factors := [(2, 1), (11393, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_11393, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_70594127 : Nat.Prime 70594127 :=
  lucasRow (root := 5) (factors := [(2, 1), (1549, 1), (22787, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_1549, List.forall_mem_cons.mpr ⟨prime_22787, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_423564763 : Nat.Prime 423564763 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 1), (70594127, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_70594127, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_2861 : Nat.Prime 2861 :=
  lucasRow (root := 2) (factors := [(2, 2), (5, 1), (11, 1), (13, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_425259041 : Nat.Prime 425259041 :=
  lucasRow (root := 3) (factors := [(2, 5), (5, 1), (929, 1), (2861, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_929, List.forall_mem_cons.mpr ⟨prime_2861, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_426957779 : Nat.Prime 426957779 :=
  lucasRow (root := 2) (factors := [(2, 1), (13, 1), (19, 1), (29, 1), (29803, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_cons.mpr ⟨prime_29, List.forall_mem_cons.mpr ⟨prime_29803, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_743 : Nat.Prime 743 :=
  lucasRow (root := 5) (factors := [(2, 1), (7, 1), (53, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_53, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_19319 : Nat.Prime 19319 :=
  lucasRow (root := 11) (factors := [(2, 1), (13, 1), (743, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_743, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_38639 : Nat.Prime 38639 :=
  lucasRow (root := 29) (factors := [(2, 1), (19319, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_19319, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_428661067 : Nat.Prime 428661067 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 1), (43, 2), (38639, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_43, List.forall_mem_cons.mpr ⟨prime_38639, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_215184449 : Nat.Prime 215184449 :=
  lucasRow (root := 3) (factors := [(2, 6), (1499, 1), (2243, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_1499, List.forall_mem_cons.mpr ⟨prime_2243, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_430368899 : Nat.Prime 430368899 :=
  lucasRow (root := 2) (factors := [(2, 1), (215184449, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_215184449, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_14153 : Nat.Prime 14153 :=
  lucasRow (root := 3) (factors := [(2, 3), (29, 1), (61, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_29, List.forall_mem_cons.mpr ⟨prime_61, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_28307 : Nat.Prime 28307 :=
  lucasRow (root := 2) (factors := [(2, 1), (14153, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_14153, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_169843 : Nat.Prime 169843 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 1), (28307, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_28307, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_679373 : Nat.Prime 679373 :=
  lucasRow (root := 2) (factors := [(2, 2), (169843, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_169843, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_432081229 : Nat.Prime 432081229 :=
  lucasRow (root := 6) (factors := [(2, 2), (3, 1), (53, 1), (679373, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_53, List.forall_mem_cons.mpr ⟨prime_679373, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_1223 : Nat.Prime 1223 :=
  lucasRow (root := 5) (factors := [(2, 1), (13, 1), (47, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_47, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_216899051 : Nat.Prime 216899051 :=
  lucasRow (root := 2) (factors := [(2, 1), (5, 2), (1223, 1), (3547, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_1223, List.forall_mem_cons.mpr ⟨prime_3547, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_433798103 : Nat.Prime 433798103 :=
  lucasRow (root := 5) (factors := [(2, 1), (216899051, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_216899051, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_6701 : Nat.Prime 6701 :=
  lucasRow (root := 2) (factors := [(2, 2), (5, 2), (67, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_67, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_53609 : Nat.Prime 53609 :=
  lucasRow (root := 3) (factors := [(2, 3), (6701, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_6701, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_435519517 : Nat.Prime 435519517 :=
  lucasRow (root := 6) (factors := [(2, 2), (3, 1), (677, 1), (53609, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_677, List.forall_mem_cons.mpr ⟨prime_53609, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_22409 : Nat.Prime 22409 :=
  lucasRow (root := 3) (factors := [(2, 3), (2801, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_2801, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_403363 : Nat.Prime 403363 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 2), (22409, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_22409, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_437245493 : Nat.Prime 437245493 :=
  lucasRow (root := 2) (factors := [(2, 2), (271, 1), (403363, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_271, List.forall_mem_cons.mpr ⟨prime_403363, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_29501 : Nat.Prime 29501 :=
  lucasRow (root := 2) (factors := [(2, 2), (5, 3), (59, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_59, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_590021 : Nat.Prime 590021 :=
  lucasRow (root := 2) (factors := [(2, 2), (5, 1), (29501, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_29501, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_1180043 : Nat.Prime 1180043 :=
  lucasRow (root := 2) (factors := [(2, 1), (590021, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_590021, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_73162667 : Nat.Prime 73162667 :=
  lucasRow (root := 2) (factors := [(2, 1), (31, 1), (1180043, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_31, List.forall_mem_cons.mpr ⟨prime_1180043, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_438976003 : Nat.Prime 438976003 :=
  lucasRow (root := 5) (factors := [(2, 1), (3, 1), (73162667, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_73162667, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_27541 : Nat.Prime 27541 :=
  lucasRow (root := 19) (factors := [(2, 2), (3, 4), (5, 1), (17, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_440711083 : Nat.Prime 440711083 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 2), (7, 1), (127, 1), (27541, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_127, List.forall_mem_cons.mpr ⟨prime_27541, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_3329 : Nat.Prime 3329 :=
  lucasRow (root := 3) (factors := [(2, 8), (13, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_442450733 : Nat.Prime 442450733 :=
  lucasRow (root := 2) (factors := [(2, 2), (149, 1), (223, 1), (3329, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_149, List.forall_mem_cons.mpr ⟨prime_223, List.forall_mem_cons.mpr ⟨prime_3329, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_1983013 : Nat.Prime 1983013 :=
  lucasRow (root := 5) (factors := [(2, 2), (3, 1), (257, 1), (643, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_257, List.forall_mem_cons.mpr ⟨prime_643, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_7932053 : Nat.Prime 7932053 :=
  lucasRow (root := 2) (factors := [(2, 2), (1983013, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_1983013, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_444194969 : Nat.Prime 444194969 :=
  lucasRow (root := 3) (factors := [(2, 3), (7, 1), (7932053, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_7932053, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_222971873 : Nat.Prime 222971873 :=
  lucasRow (root := 3) (factors := [(2, 5), (191, 3)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_191, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_445943747 : Nat.Prime 445943747 :=
  lucasRow (root := 2) (factors := [(2, 1), (222971873, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_222971873, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_5739707 : Nat.Prime 5739707 :=
  lucasRow (root := 2) (factors := [(2, 1), (7, 1), (281, 1), (1459, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_281, List.forall_mem_cons.mpr ⟨prime_1459, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_447697147 : Nat.Prime 447697147 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (13, 1), (5739707, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_5739707, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_5081 : Nat.Prime 5081 :=
  lucasRow (root := 3) (factors := [(2, 3), (5, 1), (127, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_127, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_449455099 : Nat.Prime 449455099 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 1), (23, 1), (641, 1), (5081, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_23, List.forall_mem_cons.mpr ⟨prime_641, List.forall_mem_cons.mpr ⟨prime_5081, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_18701 : Nat.Prime 18701 :=
  lucasRow (root := 2) (factors := [(2, 2), (5, 2), (11, 1), (17, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_451217729 : Nat.Prime 451217729 :=
  lucasRow (root := 3) (factors := [(2, 6), (13, 1), (29, 1), (18701, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_29, List.forall_mem_cons.mpr ⟨prime_18701, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_28311553 : Nat.Prime 28311553 :=
  lucasRow (root := 5) (factors := [(2, 20), (3, 3)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_452984849 : Nat.Prime 452984849 :=
  lucasRow (root := 3) (factors := [(2, 4), (28311553, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_28311553, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_56844577 : Nat.Prime 56844577 :=
  lucasRow (root := 5) (factors := [(2, 5), (3, 2), (31, 1), (6367, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_31, List.forall_mem_cons.mpr ⟨prime_6367, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_227378309 : Nat.Prime 227378309 :=
  lucasRow (root := 2) (factors := [(2, 2), (56844577, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_56844577, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_454756619 : Nat.Prime 454756619 :=
  lucasRow (root := 2) (factors := [(2, 1), (227378309, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_227378309, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_456533009 : Nat.Prime 456533009 :=
  lucasRow (root := 3) (factors := [(2, 4), (163, 1), (193, 1), (907, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_163, List.forall_mem_cons.mpr ⟨prime_193, List.forall_mem_cons.mpr ⟨prime_907, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_76385671 : Nat.Prime 76385671 :=
  lucasRow (root := 13) (factors := [(2, 1), (3, 1), (5, 1), (353, 1), (7213, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_353, List.forall_mem_cons.mpr ⟨prime_7213, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_458314027 : Nat.Prime 458314027 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (76385671, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_76385671, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_460099681 : Nat.Prime 460099681 :=
  lucasRow (root := 7) (factors := [(2, 5), (3, 1), (5, 1), (958541, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_958541, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_461889919 : Nat.Prime 461889919 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 3), (7, 1), (43, 1), (157, 1), (181, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_43, List.forall_mem_cons.mpr ⟨prime_157, List.forall_mem_cons.mpr ⟨prime_181, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_5051 : Nat.Prime 5051 :=
  lucasRow (root := 2) (factors := [(2, 1), (5, 2), (101, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_101, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_151531 : Nat.Prime 151531 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 1), (5, 1), (5051, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_5051, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_463684861 : Nat.Prime 463684861 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 2), (5, 1), (17, 1), (151531, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_cons.mpr ⟨prime_151531, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_16553 : Nat.Prime 16553 :=
  lucasRow (root := 3) (factors := [(2, 3), (2069, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_2069, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_33107 : Nat.Prime 33107 :=
  lucasRow (root := 2) (factors := [(2, 1), (16553, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_16553, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_465484421 : Nat.Prime 465484421 :=
  lucasRow (root := 2) (factors := [(2, 2), (5, 1), (19, 1), (37, 1), (33107, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_cons.mpr ⟨prime_37, List.forall_mem_cons.mpr ⟨prime_33107, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_78509 : Nat.Prime 78509 :=
  lucasRow (root := 3) (factors := [(2, 2), (19, 1), (1033, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_cons.mpr ⟨prime_1033, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_157019 : Nat.Prime 157019 :=
  lucasRow (root := 2) (factors := [(2, 1), (78509, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_78509, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_9735179 : Nat.Prime 9735179 :=
  lucasRow (root := 2) (factors := [(2, 1), (31, 1), (157019, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_31, List.forall_mem_cons.mpr ⟨prime_157019, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_467288593 : Nat.Prime 467288593 :=
  lucasRow (root := 10) (factors := [(2, 4), (3, 1), (9735179, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_9735179, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_11831 : Nat.Prime 11831 :=
  lucasRow (root := 7) (factors := [(2, 1), (5, 1), (7, 1), (13, 2)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_23663 : Nat.Prime 23663 :=
  lucasRow (root := 5) (factors := [(2, 1), (11831, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_11831, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_331283 : Nat.Prime 331283 :=
  lucasRow (root := 2) (factors := [(2, 1), (7, 1), (23663, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_23663, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_662567 : Nat.Prime 662567 :=
  lucasRow (root := 5) (factors := [(2, 1), (331283, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_331283, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_469097437 : Nat.Prime 469097437 :=
  lucasRow (root := 11) (factors := [(2, 2), (3, 1), (59, 1), (662567, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_59, List.forall_mem_cons.mpr ⟨prime_662567, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_6917 : Nat.Prime 6917 :=
  lucasRow (root := 2) (factors := [(2, 2), (7, 1), (13, 1), (19, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_511859 : Nat.Prime 511859 :=
  lucasRow (root := 2) (factors := [(2, 1), (37, 1), (6917, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_37, List.forall_mem_cons.mpr ⟨prime_6917, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_1023719 : Nat.Prime 1023719 :=
  lucasRow (root := 7) (factors := [(2, 1), (511859, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_511859, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_2047439 : Nat.Prime 2047439 :=
  lucasRow (root := 7) (factors := [(2, 1), (1023719, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_1023719, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_470910971 : Nat.Prime 470910971 :=
  lucasRow (root := 2) (factors := [(2, 1), (5, 1), (23, 1), (2047439, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_23, List.forall_mem_cons.mpr ⟨prime_2047439, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_71023 : Nat.Prime 71023 :=
  lucasRow (root := 6) (factors := [(2, 1), (3, 1), (7, 1), (19, 1), (89, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_cons.mpr ⟨prime_89, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_4545473 : Nat.Prime 4545473 :=
  lucasRow (root := 3) (factors := [(2, 6), (71023, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_71023, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_472729193 : Nat.Prime 472729193 :=
  lucasRow (root := 3) (factors := [(2, 3), (13, 1), (4545473, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_4545473, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_474552007 : Nat.Prime 474552007 :=
  lucasRow (root := 5) (factors := [(2, 1), (3, 1), (163, 1), (479, 1), (1013, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_163, List.forall_mem_cons.mpr ⟨prime_479, List.forall_mem_cons.mpr ⟨prime_1013, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_10273 : Nat.Prime 10273 :=
  lucasRow (root := 10) (factors := [(2, 5), (3, 1), (107, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_107, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_11593 : Nat.Prime 11593 :=
  lucasRow (root := 5) (factors := [(2, 3), (3, 2), (7, 1), (23, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_23, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_476379557 : Nat.Prime 476379557 :=
  lucasRow (root := 2) (factors := [(2, 2), (10273, 1), (11593, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_10273, List.forall_mem_cons.mpr ⟨prime_11593, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_118369 : Nat.Prime 118369 :=
  lucasRow (root := 7) (factors := [(2, 5), (3, 3), (137, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_137, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_473477 : Nat.Prime 473477 :=
  lucasRow (root := 2) (factors := [(2, 2), (118369, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_118369, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_478211771 : Nat.Prime 478211771 :=
  lucasRow (root := 2) (factors := [(2, 1), (5, 1), (101, 1), (473477, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_101, List.forall_mem_cons.mpr ⟨prime_473477, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_480048691 : Nat.Prime 480048691 :=
  lucasRow (root := 10) (factors := [(2, 1), (3, 1), (5, 1), (11, 1), (827, 1), (1759, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_827, List.forall_mem_cons.mpr ⟨prime_1759, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_3659 : Nat.Prime 3659 :=
  lucasRow (root := 2) (factors := [(2, 1), (31, 1), (59, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_31, List.forall_mem_cons.mpr ⟨prime_59, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_80315051 : Nat.Prime 80315051 :=
  lucasRow (root := 6) (factors := [(2, 1), (5, 2), (439, 1), (3659, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_439, List.forall_mem_cons.mpr ⟨prime_3659, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_481890307 : Nat.Prime 481890307 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 1), (80315051, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_80315051, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_1697 : Nat.Prime 1697 :=
  lucasRow (root := 3) (factors := [(2, 5), (53, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_53, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_483736639 : Nat.Prime 483736639 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (7, 1), (11, 1), (617, 1), (1697, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_617, List.forall_mem_cons.mpr ⟨prime_1697, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_587 : Nat.Prime 587 :=
  lucasRow (root := 2) (factors := [(2, 1), (293, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_293, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_2833 : Nat.Prime 2833 :=
  lucasRow (root := 5) (factors := [(2, 4), (3, 1), (59, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_59, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_3325943 : Nat.Prime 3325943 :=
  lucasRow (root := 5) (factors := [(2, 1), (587, 1), (2833, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_587, List.forall_mem_cons.mpr ⟨prime_2833, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_485587679 : Nat.Prime 485587679 :=
  lucasRow (root := 11) (factors := [(2, 1), (73, 1), (3325943, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_73, List.forall_mem_cons.mpr ⟨prime_3325943, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_1015507 : Nat.Prime 1015507 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 2), (56417, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_56417, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_10155071 : Nat.Prime 10155071 :=
  lucasRow (root := 11) (factors := [(2, 1), (5, 1), (1015507, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_1015507, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_121860853 : Nat.Prime 121860853 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 1), (10155071, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_10155071, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_487443413 : Nat.Prime 487443413 :=
  lucasRow (root := 2) (factors := [(2, 2), (121860853, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_121860853, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_421 : Nat.Prime 421 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 1), (5, 1), (7, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_21523 : Nat.Prime 21523 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 1), (17, 1), (211, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_cons.mpr ⟨prime_211, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_489303883 : Nat.Prime 489303883 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 3), (421, 1), (21523, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_421, List.forall_mem_cons.mpr ⟨prime_21523, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_27017 : Nat.Prime 27017 :=
  lucasRow (root := 5) (factors := [(2, 3), (11, 1), (307, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_307, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_27287171 : Nat.Prime 27287171 :=
  lucasRow (root := 2) (factors := [(2, 1), (5, 1), (101, 1), (27017, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_101, List.forall_mem_cons.mpr ⟨prime_27017, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_491169079 : Nat.Prime 491169079 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 2), (27287171, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_27287171, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_186757 : Nat.Prime 186757 :=
  lucasRow (root := 5) (factors := [(2, 2), (3, 1), (79, 1), (197, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_79, List.forall_mem_cons.mpr ⟨prime_197, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_1120543 : Nat.Prime 1120543 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (186757, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_186757, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_4482173 : Nat.Prime 4482173 :=
  lucasRow (root := 2) (factors := [(2, 2), (1120543, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_1120543, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_493039031 : Nat.Prime 493039031 :=
  lucasRow (root := 7) (factors := [(2, 1), (5, 1), (11, 1), (4482173, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_4482173, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_34369 : Nat.Prime 34369 :=
  lucasRow (root := 7) (factors := [(2, 6), (3, 1), (179, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_179, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_5155351 : Nat.Prime 5155351 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (5, 2), (34369, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_34369, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_494913697 : Nat.Prime 494913697 :=
  lucasRow (root := 5) (factors := [(2, 5), (3, 1), (5155351, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5155351, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_555697 : Nat.Prime 555697 :=
  lucasRow (root := 5) (factors := [(2, 4), (3, 2), (17, 1), (227, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_cons.mpr ⟨prime_227, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_496793119 : Nat.Prime 496793119 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (149, 1), (555697, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_149, List.forall_mem_cons.mpr ⟨prime_555697, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_4391 : Nat.Prime 4391 :=
  lucasRow (root := 14) (factors := [(2, 1), (5, 1), (439, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_439, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_2397487 : Nat.Prime 2397487 :=
  lucasRow (root := 5) (factors := [(2, 1), (3, 1), (7, 1), (13, 1), (4391, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_4391, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_498677297 : Nat.Prime 498677297 :=
  lucasRow (root := 3) (factors := [(2, 4), (13, 1), (2397487, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_2397487, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_500566193 : Nat.Prime 500566193 :=
  lucasRow (root := 3) (factors := [(2, 4), (7, 1), (37, 1), (199, 1), (607, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_37, List.forall_mem_cons.mpr ⟨prime_199, List.forall_mem_cons.mpr ⟨prime_607, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_5233957 : Nat.Prime 5233957 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 1), (7, 1), (13, 1), (4793, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_4793, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_20935829 : Nat.Prime 20935829 :=
  lucasRow (root := 2) (factors := [(2, 2), (5233957, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5233957, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_502459897 : Nat.Prime 502459897 :=
  lucasRow (root := 5) (factors := [(2, 3), (3, 1), (20935829, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_20935829, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_5857 : Nat.Prime 5857 :=
  lucasRow (root := 7) (factors := [(2, 5), (3, 1), (61, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_61, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_1218257 : Nat.Prime 1218257 :=
  lucasRow (root := 3) (factors := [(2, 4), (13, 1), (5857, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_5857, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_504358399 : Nat.Prime 504358399 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 2), (23, 1), (1218257, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_23, List.forall_mem_cons.mpr ⟨prime_1218257, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_4969 : Nat.Prime 4969 :=
  lucasRow (root := 11) (factors := [(2, 3), (3, 3), (23, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_23, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_25471 : Nat.Prime 25471 :=
  lucasRow (root := 6) (factors := [(2, 1), (3, 2), (5, 1), (283, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_283, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_506261597 : Nat.Prime 506261597 :=
  lucasRow (root := 2) (factors := [(2, 2), (4969, 1), (25471, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_4969, List.forall_mem_cons.mpr ⟨prime_25471, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_2049071 : Nat.Prime 2049071 :=
  lucasRow (root := 13) (factors := [(2, 1), (5, 1), (23, 1), (59, 1), (151, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_23, List.forall_mem_cons.mpr ⟨prime_59, List.forall_mem_cons.mpr ⟨prime_151, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_508169609 : Nat.Prime 508169609 :=
  lucasRow (root := 3) (factors := [(2, 3), (31, 1), (2049071, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_31, List.forall_mem_cons.mpr ⟨prime_2049071, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_82591 : Nat.Prime 82591 :=
  lucasRow (root := 6) (factors := [(2, 1), (3, 1), (5, 1), (2753, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_2753, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_1321457 : Nat.Prime 1321457 :=
  lucasRow (root := 3) (factors := [(2, 4), (82591, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_82591, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_510082403 : Nat.Prime 510082403 :=
  lucasRow (root := 2) (factors := [(2, 1), (193, 1), (1321457, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_193, List.forall_mem_cons.mpr ⟨prime_1321457, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_12277 : Nat.Prime 12277 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 2), (11, 1), (31, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_31, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_512000009 : Nat.Prime 512000009 :=
  lucasRow (root := 3) (factors := [(2, 3), (13, 1), (401, 1), (12277, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_401, List.forall_mem_cons.mpr ⟨prime_12277, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_2953 : Nat.Prime 2953 :=
  lucasRow (root := 13) (factors := [(2, 3), (3, 2), (41, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_41, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_513922403 : Nat.Prime 513922403 :=
  lucasRow (root := 2) (factors := [(2, 1), (7, 1), (31, 1), (401, 1), (2953, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_31, List.forall_mem_cons.mpr ⟨prime_401, List.forall_mem_cons.mpr ⟨prime_2953, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_515849669 : Nat.Prime 515849669 :=
  lucasRow (root := 2) (factors := [(2, 2), (1871, 1), (68927, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_1871, List.forall_mem_cons.mpr ⟨prime_68927, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_22349 : Nat.Prime 22349 :=
  lucasRow (root := 2) (factors := [(2, 2), (37, 1), (151, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_37, List.forall_mem_cons.mpr ⟨prime_151, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_517781633 : Nat.Prime 517781633 :=
  lucasRow (root := 3) (factors := [(2, 7), (181, 1), (22349, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_181, List.forall_mem_cons.mpr ⟨prime_22349, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_4330987 : Nat.Prime 4330987 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 1), (11, 1), (211, 1), (311, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_211, List.forall_mem_cons.mpr ⟨prime_311, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_17323949 : Nat.Prime 17323949 :=
  lucasRow (root := 2) (factors := [(2, 2), (4330987, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_4330987, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_519718471 : Nat.Prime 519718471 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (5, 1), (17323949, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_17323949, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_3491 : Nat.Prime 3491 :=
  lucasRow (root := 2) (factors := [(2, 1), (5, 1), (349, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_349, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_521660131 : Nat.Prime 521660131 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 1), (5, 1), (17, 1), (293, 1), (3491, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_cons.mpr ⟨prime_293, List.forall_mem_cons.mpr ⟨prime_3491, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_57413 : Nat.Prime 57413 :=
  lucasRow (root := 2) (factors := [(2, 2), (31, 1), (463, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_31, List.forall_mem_cons.mpr ⟨prime_463, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_8726777 : Nat.Prime 8726777 :=
  lucasRow (root := 3) (factors := [(2, 3), (19, 1), (57413, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_cons.mpr ⟨prime_57413, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_523606621 : Nat.Prime 523606621 :=
  lucasRow (root := 6) (factors := [(2, 2), (3, 1), (5, 1), (8726777, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_8726777, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_2131 : Nat.Prime 2131 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 1), (5, 1), (71, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_71, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_238673 : Nat.Prime 238673 :=
  lucasRow (root := 3) (factors := [(2, 4), (7, 1), (2131, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_2131, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_525557947 : Nat.Prime 525557947 :=
  lucasRow (root := 5) (factors := [(2, 1), (3, 1), (367, 1), (238673, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_367, List.forall_mem_cons.mpr ⟨prime_238673, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_1108223 : Nat.Prime 1108223 :=
  lucasRow (root := 5) (factors := [(2, 1), (547, 1), (1013, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_547, List.forall_mem_cons.mpr ⟨prime_1013, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_527514149 : Nat.Prime 527514149 :=
  lucasRow (root := 2) (factors := [(2, 2), (7, 1), (17, 1), (1108223, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_cons.mpr ⟨prime_1108223, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_2689 : Nat.Prime 2689 :=
  lucasRow (root := 19) (factors := [(2, 7), (3, 1), (7, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_1753229 : Nat.Prime 1753229 :=
  lucasRow (root := 2) (factors := [(2, 2), (163, 1), (2689, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_163, List.forall_mem_cons.mpr ⟨prime_2689, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_529475159 : Nat.Prime 529475159 :=
  lucasRow (root := 11) (factors := [(2, 1), (151, 1), (1753229, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_151, List.forall_mem_cons.mpr ⟨prime_1753229, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_88573501 : Nat.Prime 88573501 :=
  lucasRow (root := 18) (factors := [(2, 2), (3, 11), (5, 3)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_531441007 : Nat.Prime 531441007 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (88573501, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_88573501, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_1091 : Nat.Prime 1091 :=
  lucasRow (root := 2) (factors := [(2, 1), (5, 1), (109, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_109, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_26670587 : Nat.Prime 26670587 :=
  lucasRow (root := 2) (factors := [(2, 1), (17, 1), (719, 1), (1091, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_cons.mpr ⟨prime_719, List.forall_mem_cons.mpr ⟨prime_1091, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_533411741 : Nat.Prime 533411741 :=
  lucasRow (root := 2) (factors := [(2, 2), (5, 1), (26670587, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_26670587, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_232777 : Nat.Prime 232777 :=
  lucasRow (root := 5) (factors := [(2, 3), (3, 2), (53, 1), (61, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_53, List.forall_mem_cons.mpr ⟨prime_61, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_2327771 : Nat.Prime 2327771 :=
  lucasRow (root := 2) (factors := [(2, 1), (5, 1), (232777, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_232777, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_535387331 : Nat.Prime 535387331 :=
  lucasRow (root := 6) (factors := [(2, 1), (5, 1), (23, 1), (2327771, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_23, List.forall_mem_cons.mpr ⟨prime_2327771, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_10453 : Nat.Prime 10453 :=
  lucasRow (root := 5) (factors := [(2, 2), (3, 1), (13, 1), (67, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_67, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_134341957 : Nat.Prime 134341957 :=
  lucasRow (root := 26) (factors := [(2, 2), (3, 3), (7, 1), (17, 1), (10453, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_cons.mpr ⟨prime_10453, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_537367829 : Nat.Prime 537367829 :=
  lucasRow (root := 2) (factors := [(2, 2), (134341957, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_134341957, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_280913 : Nat.Prime 280913 :=
  lucasRow (root := 3) (factors := [(2, 4), (97, 1), (181, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_97, List.forall_mem_cons.mpr ⟨prime_181, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_3370957 : Nat.Prime 3370957 :=
  lucasRow (root := 5) (factors := [(2, 2), (3, 1), (280913, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_280913, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_13483829 : Nat.Prime 13483829 :=
  lucasRow (root := 2) (factors := [(2, 2), (3370957, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3370957, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_269676581 : Nat.Prime 269676581 :=
  lucasRow (root := 2) (factors := [(2, 2), (5, 1), (13483829, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_13483829, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_539353163 : Nat.Prime 539353163 :=
  lucasRow (root := 2) (factors := [(2, 1), (269676581, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_269676581, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_25463 : Nat.Prime 25463 :=
  lucasRow (root := 5) (factors := [(2, 1), (29, 1), (439, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_29, List.forall_mem_cons.mpr ⟨prime_439, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_541343381 : Nat.Prime 541343381 :=
  lucasRow (root := 2) (factors := [(2, 2), (5, 1), (1063, 1), (25463, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_1063, List.forall_mem_cons.mpr ⟨prime_25463, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_75109 : Nat.Prime 75109 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 1), (11, 1), (569, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_569, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_543338507 : Nat.Prime 543338507 :=
  lucasRow (root := 2) (factors := [(2, 1), (3617, 1), (75109, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3617, List.forall_mem_cons.mpr ⟨prime_75109, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_271043 : Nat.Prime 271043 :=
  lucasRow (root := 2) (factors := [(2, 1), (53, 1), (2557, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_53, List.forall_mem_cons.mpr ⟨prime_2557, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_545338517 : Nat.Prime 545338517 :=
  lucasRow (root := 2) (factors := [(2, 2), (503, 1), (271043, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_503, List.forall_mem_cons.mpr ⟨prime_271043, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_5009 : Nat.Prime 5009 :=
  lucasRow (root := 3) (factors := [(2, 4), (313, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_313, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_547343449 : Nat.Prime 547343449 :=
  lucasRow (root := 61) (factors := [(2, 3), (3, 1), (29, 1), (157, 1), (5009, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_29, List.forall_mem_cons.mpr ⟨prime_157, List.forall_mem_cons.mpr ⟨prime_5009, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_669943 : Nat.Prime 669943 :=
  lucasRow (root := 6) (factors := [(2, 1), (3, 2), (7, 1), (13, 1), (409, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_409, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_549353261 : Nat.Prime 549353261 :=
  lucasRow (root := 2) (factors := [(2, 2), (5, 1), (41, 1), (669943, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_41, List.forall_mem_cons.mpr ⟨prime_669943, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_857 : Nat.Prime 857 :=
  lucasRow (root := 3) (factors := [(2, 3), (107, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_107, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_46279 : Nat.Prime 46279 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 3), (857, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_857, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_551368007 : Nat.Prime 551368007 :=
  lucasRow (root := 5) (factors := [(2, 1), (7, 1), (23, 1), (37, 1), (46279, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_23, List.forall_mem_cons.mpr ⟨prime_37, List.forall_mem_cons.mpr ⟨prime_46279, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_553387693 : Nat.Prime 553387693 :=
  lucasRow (root := 6) (factors := [(2, 2), (3, 1), (11, 2), (13, 1), (19, 1), (1543, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_cons.mpr ⟨prime_1543, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_712067 : Nat.Prime 712067 :=
  lucasRow (root := 2) (factors := [(2, 1), (29, 1), (12277, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_29, List.forall_mem_cons.mpr ⟨prime_12277, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_555412261 : Nat.Prime 555412261 :=
  lucasRow (root := 7) (factors := [(2, 2), (3, 1), (5, 1), (13, 1), (712067, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_712067, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_9133 : Nat.Prime 9133 :=
  lucasRow (root := 6) (factors := [(2, 2), (3, 1), (761, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_761, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_2543 : Nat.Prime 2543 :=
  lucasRow (root := 5) (factors := [(2, 1), (31, 1), (41, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_31, List.forall_mem_cons.mpr ⟨prime_41, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_15259 : Nat.Prime 15259 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 1), (2543, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_2543, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_557441789 : Nat.Prime 557441789 :=
  lucasRow (root := 2) (factors := [(2, 2), (9133, 1), (15259, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_9133, List.forall_mem_cons.mpr ⟨prime_15259, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_559476227 : Nat.Prime 559476227 :=
  lucasRow (root := 2) (factors := [(2, 1), (149, 1), (223, 1), (8419, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_149, List.forall_mem_cons.mpr ⟨prime_223, List.forall_mem_cons.mpr ⟨prime_8419, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_350947 : Nat.Prime 350947 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 3), (67, 1), (97, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_67, List.forall_mem_cons.mpr ⟨prime_97, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_1403789 : Nat.Prime 1403789 :=
  lucasRow (root := 2) (factors := [(2, 2), (350947, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_350947, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_11230313 : Nat.Prime 11230313 :=
  lucasRow (root := 3) (factors := [(2, 3), (1403789, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_1403789, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_561515651 : Nat.Prime 561515651 :=
  lucasRow (root := 2) (factors := [(2, 1), (5, 2), (11230313, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_11230313, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_563559989 : Nat.Prime 563559989 :=
  lucasRow (root := 2) (factors := [(2, 2), (19, 2), (383, 1), (1019, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_cons.mpr ⟨prime_383, List.forall_mem_cons.mpr ⟨prime_1019, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_1496321 : Nat.Prime 1496321 :=
  lucasRow (root := 11) (factors := [(2, 8), (5, 1), (7, 1), (167, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_167, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_565609339 : Nat.Prime 565609339 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 3), (7, 1), (1496321, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_1496321, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_567663557 : Nat.Prime 567663557 :=
  lucasRow (root := 2) (factors := [(2, 2), (47, 1), (1409, 1), (2143, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_47, List.forall_mem_cons.mpr ⟨prime_1409, List.forall_mem_cons.mpr ⟨prime_2143, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_1491421 : Nat.Prime 1491421 :=
  lucasRow (root := 10) (factors := [(2, 2), (3, 1), (5, 1), (7, 1), (53, 1), (67, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_53, List.forall_mem_cons.mpr ⟨prime_67, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_569722823 : Nat.Prime 569722823 :=
  lucasRow (root := 5) (factors := [(2, 1), (191, 1), (1491421, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_191, List.forall_mem_cons.mpr ⟨prime_1491421, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_27073 : Nat.Prime 27073 :=
  lucasRow (root := 5) (factors := [(2, 6), (3, 2), (47, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_47, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_108293 : Nat.Prime 108293 :=
  lucasRow (root := 2) (factors := [(2, 2), (27073, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_27073, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_35736691 : Nat.Prime 35736691 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (5, 1), (11, 1), (108293, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_108293, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_571787057 : Nat.Prime 571787057 :=
  lucasRow (root := 3) (factors := [(2, 4), (35736691, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_35736691, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_98533 : Nat.Prime 98533 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 2), (7, 1), (17, 1), (23, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_cons.mpr ⟨prime_23, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_573856193 : Nat.Prime 573856193 :=
  lucasRow (root := 3) (factors := [(2, 6), (7, 1), (13, 1), (98533, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_98533, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_1453 : Nat.Prime 1453 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 1), (11, 2)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_5813 : Nat.Prime 5813 :=
  lucasRow (root := 2) (factors := [(2, 2), (1453, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_1453, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_360407 : Nat.Prime 360407 :=
  lucasRow (root := 5) (factors := [(2, 1), (31, 1), (5813, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_31, List.forall_mem_cons.mpr ⟨prime_5813, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_575930387 : Nat.Prime 575930387 :=
  lucasRow (root := 2) (factors := [(2, 1), (17, 1), (47, 1), (360407, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_cons.mpr ⟨prime_47, List.forall_mem_cons.mpr ⟨prime_360407, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_1319 : Nat.Prime 1319 :=
  lucasRow (root := 13) (factors := [(2, 1), (659, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_659, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_19919 : Nat.Prime 19919 :=
  lucasRow (root := 7) (factors := [(2, 1), (23, 1), (433, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_23, List.forall_mem_cons.mpr ⟨prime_433, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_578009543 : Nat.Prime 578009543 :=
  lucasRow (root := 5) (factors := [(2, 1), (11, 1), (1319, 1), (19919, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_1319, List.forall_mem_cons.mpr ⟨prime_19919, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_853079 : Nat.Prime 853079 :=
  lucasRow (root := 13) (factors := [(2, 1), (73, 1), (5843, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_73, List.forall_mem_cons.mpr ⟨prime_5843, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_580093721 : Nat.Prime 580093721 :=
  lucasRow (root := 3) (factors := [(2, 3), (5, 1), (17, 1), (853079, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_cons.mpr ⟨prime_853079, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_1867 : Nat.Prime 1867 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 1), (311, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_311, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_291091439 : Nat.Prime 291091439 :=
  lucasRow (root := 7) (factors := [(2, 1), (11, 1), (19, 1), (373, 1), (1867, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_cons.mpr ⟨prime_373, List.forall_mem_cons.mpr ⟨prime_1867, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_582182879 : Nat.Prime 582182879 :=
  lucasRow (root := 11) (factors := [(2, 1), (291091439, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_291091439, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_2713 : Nat.Prime 2713 :=
  lucasRow (root := 5) (factors := [(2, 3), (3, 1), (113, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_113, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_7691 : Nat.Prime 7691 :=
  lucasRow (root := 2) (factors := [(2, 1), (5, 1), (769, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_769, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_15383 : Nat.Prime 15383 :=
  lucasRow (root := 5) (factors := [(2, 1), (7691, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7691, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_584277107 : Nat.Prime 584277107 :=
  lucasRow (root := 5) (factors := [(2, 1), (7, 1), (2713, 1), (15383, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_2713, List.forall_mem_cons.mpr ⟨prime_15383, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_77563 : Nat.Prime 77563 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 2), (31, 1), (139, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_31, List.forall_mem_cons.mpr ⟨prime_139, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_586376281 : Nat.Prime 586376281 :=
  lucasRow (root := 22) (factors := [(2, 3), (3, 3), (5, 1), (7, 1), (77563, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_77563, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_1709 : Nat.Prime 1709 :=
  lucasRow (root := 3) (factors := [(2, 2), (7, 1), (61, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_61, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_1913 : Nat.Prime 1913 :=
  lucasRow (root := 3) (factors := [(2, 3), (239, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_239, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_172171 : Nat.Prime 172171 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 2), (5, 1), (1913, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_1913, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_588480479 : Nat.Prime 588480479 :=
  lucasRow (root := 11) (factors := [(2, 1), (1709, 1), (172171, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_1709, List.forall_mem_cons.mpr ⟨prime_172171, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_234361 : Nat.Prime 234361 :=
  lucasRow (root := 11) (factors := [(2, 3), (3, 3), (5, 1), (7, 1), (31, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_31, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_590589721 : Nat.Prime 590589721 :=
  lucasRow (root := 11) (factors := [(2, 3), (3, 2), (5, 1), (7, 1), (234361, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_234361, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_148176013 : Nat.Prime 148176013 :=
  lucasRow (root := 5) (factors := [(2, 2), (3, 1), (17, 1), (181, 1), (4013, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_cons.mpr ⟨prime_181, List.forall_mem_cons.mpr ⟨prime_4013, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_592704053 : Nat.Prime 592704053 :=
  lucasRow (root := 2) (factors := [(2, 2), (148176013, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_148176013, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_4373701 : Nat.Prime 4373701 :=
  lucasRow (root := 6) (factors := [(2, 2), (3, 1), (5, 2), (61, 1), (239, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_61, List.forall_mem_cons.mpr ⟨prime_239, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_594823337 : Nat.Prime 594823337 :=
  lucasRow (root := 3) (factors := [(2, 3), (17, 1), (4373701, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_cons.mpr ⟨prime_4373701, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_3511457 : Nat.Prime 3511457 :=
  lucasRow (root := 5) (factors := [(2, 5), (13, 1), (23, 1), (367, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_23, List.forall_mem_cons.mpr ⟨prime_367, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_596947691 : Nat.Prime 596947691 :=
  lucasRow (root := 2) (factors := [(2, 1), (5, 1), (17, 1), (3511457, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_cons.mpr ⟨prime_3511457, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_468029 : Nat.Prime 468029 :=
  lucasRow (root := 2) (factors := [(2, 2), (11, 2), (967, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_967, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_599077121 : Nat.Prime 599077121 :=
  lucasRow (root := 3) (factors := [(2, 8), (5, 1), (468029, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_468029, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_726101 : Nat.Prime 726101 :=
  lucasRow (root := 2) (factors := [(2, 2), (5, 2), (53, 1), (137, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_53, List.forall_mem_cons.mpr ⟨prime_137, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_601211629 : Nat.Prime 601211629 :=
  lucasRow (root := 6) (factors := [(2, 2), (3, 2), (23, 1), (726101, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_23, List.forall_mem_cons.mpr ⟨prime_726101, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_817549 : Nat.Prime 817549 :=
  lucasRow (root := 6) (factors := [(2, 2), (3, 1), (193, 1), (353, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_193, List.forall_mem_cons.mpr ⟨prime_353, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_603351163 : Nat.Prime 603351163 :=
  lucasRow (root := 7) (factors := [(2, 1), (3, 2), (41, 1), (817549, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_41, List.forall_mem_cons.mpr ⟨prime_817549, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_247343 : Nat.Prime 247343 :=
  lucasRow (root := 13) (factors := [(2, 1), (19, 1), (23, 1), (283, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_cons.mpr ⟨prime_23, List.forall_mem_cons.mpr ⟨prime_283, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_5936233 : Nat.Prime 5936233 :=
  lucasRow (root := 5) (factors := [(2, 3), (3, 1), (247343, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_247343, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_605495767 : Nat.Prime 605495767 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (17, 1), (5936233, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_cons.mpr ⟨prime_5936233, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_607645429 : Nat.Prime 607645429 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 1), (13, 1), (631, 1), (6173, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_631, List.forall_mem_cons.mpr ⟨prime_6173, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_104561 : Nat.Prime 104561 :=
  lucasRow (root := 6) (factors := [(2, 4), (5, 1), (1307, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_1307, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_1254733 : Nat.Prime 1254733 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 1), (104561, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_104561, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_609800239 : Nat.Prime 609800239 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 5), (1254733, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_1254733, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_15299003 : Nat.Prime 15299003 :=
  lucasRow (root := 2) (factors := [(2, 1), (23, 1), (103, 1), (3229, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_23, List.forall_mem_cons.mpr ⟨prime_103, List.forall_mem_cons.mpr ⟨prime_3229, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_305980061 : Nat.Prime 305980061 :=
  lucasRow (root := 3) (factors := [(2, 2), (5, 1), (15299003, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_15299003, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_611960123 : Nat.Prime 611960123 :=
  lucasRow (root := 2) (factors := [(2, 1), (305980061, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_305980061, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_1999 : Nat.Prime 1999 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 3), (37, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_37, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_19991 : Nat.Prime 19991 :=
  lucasRow (root := 11) (factors := [(2, 1), (5, 1), (1999, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_1999, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_639713 : Nat.Prime 639713 :=
  lucasRow (root := 3) (factors := [(2, 5), (19991, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_19991, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_1279427 : Nat.Prime 1279427 :=
  lucasRow (root := 2) (factors := [(2, 1), (639713, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_639713, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_10235417 : Nat.Prime 10235417 :=
  lucasRow (root := 3) (factors := [(2, 3), (1279427, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_1279427, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_614125021 : Nat.Prime 614125021 :=
  lucasRow (root := 7) (factors := [(2, 2), (3, 1), (5, 1), (10235417, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_10235417, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_1613 : Nat.Prime 1613 :=
  lucasRow (root := 3) (factors := [(2, 2), (13, 1), (31, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_31, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_30814753 : Nat.Prime 30814753 :=
  lucasRow (root := 5) (factors := [(2, 5), (3, 1), (199, 1), (1613, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_199, List.forall_mem_cons.mpr ⟨prime_1613, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_308147531 : Nat.Prime 308147531 :=
  lucasRow (root := 2) (factors := [(2, 1), (5, 1), (30814753, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_30814753, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_616295063 : Nat.Prime 616295063 :=
  lucasRow (root := 5) (factors := [(2, 1), (308147531, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_308147531, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_4987663 : Nat.Prime 4987663 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (277, 1), (3001, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_277, List.forall_mem_cons.mpr ⟨prime_3001, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_618470213 : Nat.Prime 618470213 :=
  lucasRow (root := 2) (factors := [(2, 2), (31, 1), (4987663, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_31, List.forall_mem_cons.mpr ⟨prime_4987663, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_12689 : Nat.Prime 12689 :=
  lucasRow (root := 3) (factors := [(2, 4), (13, 1), (61, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_61, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_101513 : Nat.Prime 101513 :=
  lucasRow (root := 3) (factors := [(2, 3), (12689, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_12689, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_620650483 : Nat.Prime 620650483 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 1), (1019, 1), (101513, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_1019, List.forall_mem_cons.mpr ⟨prime_101513, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_167429 : Nat.Prime 167429 :=
  lucasRow (root := 2) (factors := [(2, 2), (19, 1), (2203, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_cons.mpr ⟨prime_2203, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_622835881 : Nat.Prime 622835881 :=
  lucasRow (root := 7) (factors := [(2, 3), (3, 1), (5, 1), (31, 1), (167429, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_31, List.forall_mem_cons.mpr ⟨prime_167429, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_2213 : Nat.Prime 2213 :=
  lucasRow (root := 2) (factors := [(2, 2), (7, 1), (79, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_79, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_625026443 : Nat.Prime 625026443 :=
  lucasRow (root := 2) (factors := [(2, 1), (283, 1), (499, 1), (2213, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_283, List.forall_mem_cons.mpr ⟨prime_499, List.forall_mem_cons.mpr ⟨prime_2213, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_60919 : Nat.Prime 60919 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (11, 1), (13, 1), (71, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_71, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_28510093 : Nat.Prime 28510093 :=
  lucasRow (root := 7) (factors := [(2, 2), (3, 2), (13, 1), (60919, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_60919, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_627222047 : Nat.Prime 627222047 :=
  lucasRow (root := 5) (factors := [(2, 1), (11, 1), (28510093, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_28510093, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_6883 : Nat.Prime 6883 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 1), (31, 1), (37, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_31, List.forall_mem_cons.mpr ⟨prime_37, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_15241 : Nat.Prime 15241 :=
  lucasRow (root := 11) (factors := [(2, 3), (3, 1), (5, 1), (127, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_127, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_629422819 : Nat.Prime 629422819 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 1), (6883, 1), (15241, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_6883, List.forall_mem_cons.mpr ⟨prime_15241, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_4597 : Nat.Prime 4597 :=
  lucasRow (root := 5) (factors := [(2, 2), (3, 1), (383, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_383, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_689551 : Nat.Prime 689551 :=
  lucasRow (root := 11) (factors := [(2, 1), (3, 1), (5, 2), (4597, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_4597, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_631628717 : Nat.Prime 631628717 :=
  lucasRow (root := 2) (factors := [(2, 2), (229, 1), (689551, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_229, List.forall_mem_cons.mpr ⟨prime_689551, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_2341 : Nat.Prime 2341 :=
  lucasRow (root := 7) (factors := [(2, 2), (3, 2), (5, 1), (13, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_633839797 : Nat.Prime 633839797 :=
  lucasRow (root := 5) (factors := [(2, 2), (3, 3), (23, 1), (109, 1), (2341, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_23, List.forall_mem_cons.mpr ⟨prime_109, List.forall_mem_cons.mpr ⟨prime_2341, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_636056017 : Nat.Prime 636056017 :=
  lucasRow (root := 10) (factors := [(2, 4), (3, 1), (31, 1), (427457, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_31, List.forall_mem_cons.mpr ⟨prime_427457, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_298819 : Nat.Prime 298819 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 2), (13, 1), (1277, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_1277, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_53189783 : Nat.Prime 53189783 :=
  lucasRow (root := 5) (factors := [(2, 1), (89, 1), (298819, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_89, List.forall_mem_cons.mpr ⟨prime_298819, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_638277397 : Nat.Prime 638277397 :=
  lucasRow (root := 6) (factors := [(2, 2), (3, 1), (53189783, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_53189783, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_640503943 : Nat.Prime 640503943 :=
  lucasRow (root := 6) (factors := [(2, 1), (3, 1), (13, 1), (2777, 1), (2957, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_2777, List.forall_mem_cons.mpr ⟨prime_2957, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_8087 : Nat.Prime 8087 :=
  lucasRow (root := 5) (factors := [(2, 1), (13, 1), (311, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_311, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_48523 : Nat.Prime 48523 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (8087, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_8087, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_642735659 : Nat.Prime 642735659 :=
  lucasRow (root := 2) (factors := [(2, 1), (37, 1), (179, 1), (48523, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_37, List.forall_mem_cons.mpr ⟨prime_179, List.forall_mem_cons.mpr ⟨prime_48523, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_13063 : Nat.Prime 13063 :=
  lucasRow (root := 5) (factors := [(2, 1), (3, 1), (7, 1), (311, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_311, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_644972563 : Nat.Prime 644972563 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 2), (13, 1), (211, 1), (13063, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_211, List.forall_mem_cons.mpr ⟨prime_13063, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_127807 : Nat.Prime 127807 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (7, 1), (17, 1), (179, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_cons.mpr ⟨prime_179, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_647214649 : Nat.Prime 647214649 :=
  lucasRow (root := 41) (factors := [(2, 3), (3, 1), (211, 1), (127807, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_211, List.forall_mem_cons.mpr ⟨prime_127807, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_160997 : Nat.Prime 160997 :=
  lucasRow (root := 2) (factors := [(2, 2), (11, 1), (3659, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_3659, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_649461899 : Nat.Prime 649461899 :=
  lucasRow (root := 2) (factors := [(2, 1), (2017, 1), (160997, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_2017, List.forall_mem_cons.mpr ⟨prime_160997, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_99377 : Nat.Prime 99377 :=
  lucasRow (root := 3) (factors := [(2, 4), (6211, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_6211, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_651714367 : Nat.Prime 651714367 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (1093, 1), (99377, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_1093, List.forall_mem_cons.mpr ⟨prime_99377, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_1197751 : Nat.Prime 1197751 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (5, 3), (1597, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_1597, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_653972047 : Nat.Prime 653972047 :=
  lucasRow (root := 6) (factors := [(2, 1), (3, 1), (7, 1), (13, 1), (1197751, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_1197751, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_78497 : Nat.Prime 78497 :=
  lucasRow (root := 3) (factors := [(2, 5), (11, 1), (223, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_223, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_656234921 : Nat.Prime 656234921 :=
  lucasRow (root := 15) (factors := [(2, 3), (5, 1), (11, 1), (19, 1), (78497, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_cons.mpr ⟨prime_78497, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_2963 : Nat.Prime 2963 :=
  lucasRow (root := 2) (factors := [(2, 1), (1481, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_1481, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_111121 : Nat.Prime 111121 :=
  lucasRow (root := 7) (factors := [(2, 4), (3, 1), (5, 1), (463, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_463, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_658503047 : Nat.Prime 658503047 :=
  lucasRow (root := 5) (factors := [(2, 1), (2963, 1), (111121, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_2963, List.forall_mem_cons.mpr ⟨prime_111121, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_1032463 : Nat.Prime 1032463 :=
  lucasRow (root := 11) (factors := [(2, 1), (3, 2), (41, 1), (1399, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_41, List.forall_mem_cons.mpr ⟨prime_1399, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_660776321 : Nat.Prime 660776321 :=
  lucasRow (root := 6) (factors := [(2, 7), (5, 1), (1032463, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_1032463, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_55254571 : Nat.Prime 55254571 :=
  lucasRow (root := 10) (factors := [(2, 1), (3, 1), (5, 1), (7, 1), (29, 1), (43, 1), (211, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_29, List.forall_mem_cons.mpr ⟨prime_43, List.forall_mem_cons.mpr ⟨prime_211, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_663054853 : Nat.Prime 663054853 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 1), (55254571, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_55254571, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_4003 : Nat.Prime 4003 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 1), (23, 1), (29, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_23, List.forall_mem_cons.mpr ⟨prime_29, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_665338631 : Nat.Prime 665338631 :=
  lucasRow (root := 11) (factors := [(2, 1), (5, 1), (11, 1), (1511, 1), (4003, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_1511, List.forall_mem_cons.mpr ⟨prime_4003, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_267479 : Nat.Prime 267479 :=
  lucasRow (root := 7) (factors := [(2, 1), (17, 1), (7867, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_cons.mpr ⟨prime_7867, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_12838993 : Nat.Prime 12838993 :=
  lucasRow (root := 5) (factors := [(2, 4), (3, 1), (267479, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_267479, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_667627637 : Nat.Prime 667627637 :=
  lucasRow (root := 2) (factors := [(2, 2), (13, 1), (12838993, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_12838993, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_112403 : Nat.Prime 112403 :=
  lucasRow (root := 2) (factors := [(2, 1), (43, 1), (1307, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_43, List.forall_mem_cons.mpr ⟨prime_1307, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_669921881 : Nat.Prime 669921881 :=
  lucasRow (root := 3) (factors := [(2, 3), (5, 1), (149, 1), (112403, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_149, List.forall_mem_cons.mpr ⟨prime_112403, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_533509 : Nat.Prime 533509 :=
  lucasRow (root := 10) (factors := [(2, 2), (3, 1), (23, 1), (1933, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_23, List.forall_mem_cons.mpr ⟨prime_1933, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_9603163 : Nat.Prime 9603163 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 2), (533509, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_533509, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_672221411 : Nat.Prime 672221411 :=
  lucasRow (root := 2) (factors := [(2, 1), (5, 1), (7, 1), (9603163, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_9603163, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_308849 : Nat.Prime 308849 :=
  lucasRow (root := 3) (factors := [(2, 4), (97, 1), (199, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_97, List.forall_mem_cons.mpr ⟨prime_199, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_674526217 : Nat.Prime 674526217 :=
  lucasRow (root := 15) (factors := [(2, 3), (3, 1), (7, 1), (13, 1), (308849, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_308849, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_48023 : Nat.Prime 48023 :=
  lucasRow (root := 5) (factors := [(2, 1), (13, 1), (1847, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_1847, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_676836163 : Nat.Prime 676836163 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 5), (29, 1), (48023, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_29, List.forall_mem_cons.mpr ⟨prime_48023, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_4211 : Nat.Prime 4211 :=
  lucasRow (root := 6) (factors := [(2, 1), (5, 1), (421, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_421, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_505321 : Nat.Prime 505321 :=
  lucasRow (root := 13) (factors := [(2, 3), (3, 1), (5, 1), (4211, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_4211, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_56595953 : Nat.Prime 56595953 :=
  lucasRow (root := 3) (factors := [(2, 4), (7, 1), (505321, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_505321, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_113191907 : Nat.Prime 113191907 :=
  lucasRow (root := 2) (factors := [(2, 1), (56595953, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_56595953, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_679151443 : Nat.Prime 679151443 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (113191907, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_113191907, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_681472003 : Nat.Prime 681472003 :=
  lucasRow (root := 17) (factors := [(2, 1), (3, 1), (157, 1), (457, 1), (1583, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_157, List.forall_mem_cons.mpr ⟨prime_457, List.forall_mem_cons.mpr ⟨prime_1583, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_29671 : Nat.Prime 29671 :=
  lucasRow (root := 6) (factors := [(2, 1), (3, 1), (5, 1), (23, 1), (43, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_23, List.forall_mem_cons.mpr ⟨prime_43, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_683797867 : Nat.Prime 683797867 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 1), (23, 1), (167, 1), (29671, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_23, List.forall_mem_cons.mpr ⟨prime_167, List.forall_mem_cons.mpr ⟨prime_29671, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_343064489 : Nat.Prime 343064489 :=
  lucasRow (root := 3) (factors := [(2, 3), (13, 1), (17, 1), (61, 1), (3181, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_cons.mpr ⟨prime_61, List.forall_mem_cons.mpr ⟨prime_3181, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_686128979 : Nat.Prime 686128979 :=
  lucasRow (root := 2) (factors := [(2, 1), (343064489, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_343064489, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_134047 : Nat.Prime 134047 :=
  lucasRow (root := 6) (factors := [(2, 1), (3, 2), (11, 1), (677, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_677, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_172116349 : Nat.Prime 172116349 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 1), (107, 1), (134047, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_107, List.forall_mem_cons.mpr ⟨prime_134047, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_688465397 : Nat.Prime 688465397 :=
  lucasRow (root := 2) (factors := [(2, 2), (172116349, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_172116349, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_690807113 : Nat.Prime 690807113 :=
  lucasRow (root := 3) (factors := [(2, 3), (421, 1), (443, 1), (463, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_421, List.forall_mem_cons.mpr ⟨prime_443, List.forall_mem_cons.mpr ⟨prime_463, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_693154127 : Nat.Prime 693154127 :=
  lucasRow (root := 5) (factors := [(2, 1), (7, 1), (73, 1), (443, 1), (1531, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_73, List.forall_mem_cons.mpr ⟨prime_443, List.forall_mem_cons.mpr ⟨prime_1531, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_115917743 : Nat.Prime 115917743 :=
  lucasRow (root := 5) (factors := [(2, 1), (31, 2), (41, 1), (1471, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_31, List.forall_mem_cons.mpr ⟨prime_41, List.forall_mem_cons.mpr ⟨prime_1471, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_695506459 : Nat.Prime 695506459 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 1), (115917743, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_115917743, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_164513 : Nat.Prime 164513 :=
  lucasRow (root := 3) (factors := [(2, 5), (53, 1), (97, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_53, List.forall_mem_cons.mpr ⟨prime_97, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_697864147 : Nat.Prime 697864147 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 1), (7, 1), (101, 1), (164513, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_101, List.forall_mem_cons.mpr ⟨prime_164513, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_12671 : Nat.Prime 12671 :=
  lucasRow (root := 14) (factors := [(2, 1), (5, 1), (7, 1), (181, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_181, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_25343 : Nat.Prime 25343 :=
  lucasRow (root := 5) (factors := [(2, 1), (12671, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_12671, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_700227091 : Nat.Prime 700227091 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 2), (5, 1), (307, 1), (25343, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_307, List.forall_mem_cons.mpr ⟨prime_25343, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_702595381 : Nat.Prime 702595381 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 1), (5, 1), (17, 1), (821, 1), (839, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_cons.mpr ⟨prime_821, List.forall_mem_cons.mpr ⟨prime_839, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_995719 : Nat.Prime 995719 :=
  lucasRow (root := 6) (factors := [(2, 1), (3, 1), (263, 1), (631, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_263, List.forall_mem_cons.mpr ⟨prime_631, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_704969053 : Nat.Prime 704969053 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 1), (59, 1), (995719, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_59, List.forall_mem_cons.mpr ⟨prime_995719, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_1667 : Nat.Prime 1667 :=
  lucasRow (root := 2) (factors := [(2, 1), (7, 2), (17, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_113357 : Nat.Prime 113357 :=
  lucasRow (root := 2) (factors := [(2, 2), (17, 1), (1667, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_cons.mpr ⟨prime_1667, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_2267141 : Nat.Prime 2267141 :=
  lucasRow (root := 2) (factors := [(2, 2), (5, 1), (113357, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_113357, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_176836999 : Nat.Prime 176836999 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (13, 1), (2267141, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_2267141, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_707347997 : Nat.Prime 707347997 :=
  lucasRow (root := 2) (factors := [(2, 2), (176836999, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_176836999, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_2837 : Nat.Prime 2837 :=
  lucasRow (root := 2) (factors := [(2, 2), (709, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_709, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_709732291 : Nat.Prime 709732291 :=
  lucasRow (root := 11) (factors := [(2, 1), (3, 1), (5, 1), (31, 1), (269, 1), (2837, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_31, List.forall_mem_cons.mpr ⟨prime_269, List.forall_mem_cons.mpr ⟨prime_2837, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_712122031 : Nat.Prime 712122031 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 4), (5, 1), (41, 2), (523, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_41, List.forall_mem_cons.mpr ⟨prime_523, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_714516991 : Nat.Prime 714516991 :=
  lucasRow (root := 6) (factors := [(2, 1), (3, 1), (5, 1), (11, 1), (37, 1), (139, 1), (421, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_37, List.forall_mem_cons.mpr ⟨prime_139, List.forall_mem_cons.mpr ⟨prime_421, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_5477 : Nat.Prime 5477 :=
  lucasRow (root := 2) (factors := [(2, 2), (37, 2)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_37, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_716917393 : Nat.Prime 716917393 :=
  lucasRow (root := 5) (factors := [(2, 4), (3, 4), (101, 1), (5477, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_101, List.forall_mem_cons.mpr ⟨prime_5477, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_359661569 : Nat.Prime 359661569 :=
  lucasRow (root := 3) (factors := [(2, 20), (7, 3)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_719323139 : Nat.Prime 719323139 :=
  lucasRow (root := 2) (factors := [(2, 1), (359661569, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_359661569, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_1051 : Nat.Prime 1051 :=
  lucasRow (root := 7) (factors := [(2, 1), (3, 1), (5, 2), (7, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_721734313 : Nat.Prime 721734313 :=
  lucasRow (root := 10) (factors := [(2, 3), (3, 1), (13, 1), (31, 1), (71, 1), (1051, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_31, List.forall_mem_cons.mpr ⟨prime_71, List.forall_mem_cons.mpr ⟨prime_1051, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_3259 : Nat.Prime 3259 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 2), (181, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_181, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_716981 : Nat.Prime 716981 :=
  lucasRow (root := 2) (factors := [(2, 2), (5, 1), (11, 1), (3259, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_3259, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_724150811 : Nat.Prime 724150811 :=
  lucasRow (root := 2) (factors := [(2, 1), (5, 1), (101, 1), (716981, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_101, List.forall_mem_cons.mpr ⟨prime_716981, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_7583 : Nat.Prime 7583 :=
  lucasRow (root := 5) (factors := [(2, 1), (17, 1), (223, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_cons.mpr ⟨prime_223, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_726572729 : Nat.Prime 726572729 :=
  lucasRow (root := 3) (factors := [(2, 3), (7, 1), (29, 1), (59, 1), (7583, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_29, List.forall_mem_cons.mpr ⟨prime_59, List.forall_mem_cons.mpr ⟨prime_7583, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_17357143 : Nat.Prime 17357143 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (11, 1), (409, 1), (643, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_409, List.forall_mem_cons.mpr ⟨prime_643, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_729000007 : Nat.Prime 729000007 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (7, 1), (17357143, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_17357143, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_5413 : Nat.Prime 5413 :=
  lucasRow (root := 5) (factors := [(2, 2), (3, 1), (11, 1), (41, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_41, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_32479 : Nat.Prime 32479 :=
  lucasRow (root := 6) (factors := [(2, 1), (3, 1), (5413, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5413, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_129917 : Nat.Prime 129917 :=
  lucasRow (root := 2) (factors := [(2, 2), (32479, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_32479, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_731432711 : Nat.Prime 731432711 :=
  lucasRow (root := 7) (factors := [(2, 1), (5, 1), (563, 1), (129917, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_563, List.forall_mem_cons.mpr ⟨prime_129917, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_487 : Nat.Prime 487 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 5)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_1949 : Nat.Prime 1949 :=
  lucasRow (root := 2) (factors := [(2, 2), (487, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_487, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_339127 : Nat.Prime 339127 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (29, 1), (1949, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_29, List.forall_mem_cons.mpr ⟨prime_1949, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_733870829 : Nat.Prime 733870829 :=
  lucasRow (root := 2) (factors := [(2, 2), (541, 1), (339127, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_541, List.forall_mem_cons.mpr ⟨prime_339127, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_4093 : Nat.Prime 4093 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 1), (11, 1), (31, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_31, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_736314329 : Nat.Prime 736314329 :=
  lucasRow (root := 3) (factors := [(2, 3), (113, 1), (199, 1), (4093, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_113, List.forall_mem_cons.mpr ⟨prime_199, List.forall_mem_cons.mpr ⟨prime_4093, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_5227 : Nat.Prime 5227 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 1), (13, 1), (67, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_67, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_738763273 : Nat.Prime 738763273 :=
  lucasRow (root := 7) (factors := [(2, 3), (3, 2), (13, 1), (151, 1), (5227, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_151, List.forall_mem_cons.mpr ⟨prime_5227, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_741217651 : Nat.Prime 741217651 :=
  lucasRow (root := 12) (factors := [(2, 1), (3, 1), (5, 2), (67, 1), (131, 1), (563, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_67, List.forall_mem_cons.mpr ⟨prime_131, List.forall_mem_cons.mpr ⟨prime_563, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_2161853 : Nat.Prime 2161853 :=
  lucasRow (root := 2) (factors := [(2, 2), (7, 1), (11, 1), (7019, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_7019, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_743677433 : Nat.Prime 743677433 :=
  lucasRow (root := 3) (factors := [(2, 3), (43, 1), (2161853, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_43, List.forall_mem_cons.mpr ⟨prime_2161853, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_2693 : Nat.Prime 2693 :=
  lucasRow (root := 2) (factors := [(2, 2), (673, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_673, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_5387 : Nat.Prime 5387 :=
  lucasRow (root := 2) (factors := [(2, 1), (2693, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_2693, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_12034559 : Nat.Prime 12034559 :=
  lucasRow (root := 11) (factors := [(2, 1), (1117, 1), (5387, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_1117, List.forall_mem_cons.mpr ⟨prime_5387, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_746142659 : Nat.Prime 746142659 :=
  lucasRow (root := 2) (factors := [(2, 1), (31, 1), (12034559, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_31, List.forall_mem_cons.mpr ⟨prime_12034559, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_131891 : Nat.Prime 131891 :=
  lucasRow (root := 6) (factors := [(2, 1), (5, 1), (11, 2), (109, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_109, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_748613317 : Nat.Prime 748613317 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 1), (11, 1), (43, 1), (131891, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_43, List.forall_mem_cons.mpr ⟨prime_131891, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_751089431 : Nat.Prime 751089431 :=
  lucasRow (root := 7) (factors := [(2, 1), (5, 1), (7, 1), (13, 1), (67, 1), (97, 1), (127, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_67, List.forall_mem_cons.mpr ⟨prime_97, List.forall_mem_cons.mpr ⟨prime_127, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_10139 : Nat.Prime 10139 :=
  lucasRow (root := 2) (factors := [(2, 1), (37, 1), (137, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_37, List.forall_mem_cons.mpr ⟨prime_137, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_753571037 : Nat.Prime 753571037 :=
  lucasRow (root := 2) (factors := [(2, 2), (17, 1), (1093, 1), (10139, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_cons.mpr ⟨prime_1093, List.forall_mem_cons.mpr ⟨prime_10139, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_276337 : Nat.Prime 276337 :=
  lucasRow (root := 5) (factors := [(2, 4), (3, 2), (19, 1), (101, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_cons.mpr ⟨prime_101, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_756058033 : Nat.Prime 756058033 :=
  lucasRow (root := 7) (factors := [(2, 4), (3, 2), (19, 1), (276337, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_cons.mpr ⟨prime_276337, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_3359 : Nat.Prime 3359 :=
  lucasRow (root := 11) (factors := [(2, 1), (23, 1), (73, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_23, List.forall_mem_cons.mpr ⟨prime_73, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_6719 : Nat.Prime 6719 :=
  lucasRow (root := 11) (factors := [(2, 1), (3359, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3359, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_322513 : Nat.Prime 322513 :=
  lucasRow (root := 5) (factors := [(2, 4), (3, 1), (6719, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_6719, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_758550577 : Nat.Prime 758550577 :=
  lucasRow (root := 5) (factors := [(2, 4), (3, 1), (7, 2), (322513, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_322513, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_1861 : Nat.Prime 1861 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 1), (5, 1), (31, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_31, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_761048507 : Nat.Prime 761048507 :=
  lucasRow (root := 2) (factors := [(2, 1), (73, 1), (1861, 1), (2801, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_73, List.forall_mem_cons.mpr ⟨prime_1861, List.forall_mem_cons.mpr ⟨prime_2801, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_206477 : Nat.Prime 206477 :=
  lucasRow (root := 2) (factors := [(2, 2), (41, 1), (1259, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_41, List.forall_mem_cons.mpr ⟨prime_1259, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_763551947 : Nat.Prime 763551947 :=
  lucasRow (root := 2) (factors := [(2, 1), (43, 2), (206477, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_43, List.forall_mem_cons.mpr ⟨prime_206477, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_11606983 : Nat.Prime 11606983 :=
  lucasRow (root := 6) (factors := [(2, 1), (3, 1), (389, 1), (4973, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_389, List.forall_mem_cons.mpr ⟨prime_4973, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_766060879 : Nat.Prime 766060879 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (11, 1), (11606983, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_11606983, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_87557 : Nat.Prime 87557 :=
  lucasRow (root := 3) (factors := [(2, 2), (7, 1), (53, 1), (59, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_53, List.forall_mem_cons.mpr ⟨prime_59, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_768575347 : Nat.Prime 768575347 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 1), (7, 1), (11, 1), (19, 1), (87557, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_cons.mpr ⟨prime_87557, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_108881 : Nat.Prime 108881 :=
  lucasRow (root := 3) (factors := [(2, 4), (5, 1), (1361, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_1361, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_771095243 : Nat.Prime 771095243 :=
  lucasRow (root := 2) (factors := [(2, 1), (3541, 1), (108881, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3541, List.forall_mem_cons.mpr ⟨prime_108881, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_773620651 : Nat.Prime 773620651 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 2), (5, 2), (11, 1), (373, 1), (419, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_373, List.forall_mem_cons.mpr ⟨prime_419, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_1763981 : Nat.Prime 1763981 :=
  lucasRow (root := 2) (factors := [(2, 2), (5, 1), (89, 1), (991, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_89, List.forall_mem_cons.mpr ⟨prime_991, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_776151641 : Nat.Prime 776151641 :=
  lucasRow (root := 3) (factors := [(2, 3), (5, 1), (11, 1), (1763981, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_1763981, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_184087 : Nat.Prime 184087 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 3), (7, 1), (487, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_487, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_778688011 : Nat.Prime 778688011 :=
  lucasRow (root := 10) (factors := [(2, 1), (3, 2), (5, 1), (47, 1), (184087, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_47, List.forall_mem_cons.mpr ⟨prime_184087, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_847321 : Nat.Prime 847321 :=
  lucasRow (root := 7) (factors := [(2, 3), (3, 1), (5, 1), (23, 1), (307, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_23, List.forall_mem_cons.mpr ⟨prime_307, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_781229963 : Nat.Prime 781229963 :=
  lucasRow (root := 2) (factors := [(2, 1), (461, 1), (847321, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_461, List.forall_mem_cons.mpr ⟨prime_847321, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_31477 : Nat.Prime 31477 :=
  lucasRow (root := 6) (factors := [(2, 2), (3, 1), (43, 1), (61, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_43, List.forall_mem_cons.mpr ⟨prime_61, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_5225183 : Nat.Prime 5225183 :=
  lucasRow (root := 5) (factors := [(2, 1), (83, 1), (31477, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_83, List.forall_mem_cons.mpr ⟨prime_31477, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_783777451 : Nat.Prime 783777451 :=
  lucasRow (root := 7) (factors := [(2, 1), (3, 1), (5, 2), (5225183, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_5225183, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_374443 : Nat.Prime 374443 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 1), (17, 1), (3671, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_cons.mpr ⟨prime_3671, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_3744431 : Nat.Prime 3744431 :=
  lucasRow (root := 11) (factors := [(2, 1), (5, 1), (374443, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_374443, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_786330511 : Nat.Prime 786330511 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (5, 1), (7, 1), (3744431, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_3744431, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_4129 : Nat.Prime 4129 :=
  lucasRow (root := 13) (factors := [(2, 5), (3, 1), (43, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_43, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_338579 : Nat.Prime 338579 :=
  lucasRow (root := 2) (factors := [(2, 1), (41, 1), (4129, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_41, List.forall_mem_cons.mpr ⟨prime_4129, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_788889071 : Nat.Prime 788889071 :=
  lucasRow (root := 11) (factors := [(2, 1), (5, 1), (233, 1), (338579, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_233, List.forall_mem_cons.mpr ⟨prime_338579, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_27481 : Nat.Prime 27481 :=
  lucasRow (root := 7) (factors := [(2, 3), (3, 1), (5, 1), (229, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_229, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_2473291 : Nat.Prime 2473291 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 2), (5, 1), (27481, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_27481, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_98931641 : Nat.Prime 98931641 :=
  lucasRow (root := 3) (factors := [(2, 3), (5, 1), (2473291, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_2473291, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_791453129 : Nat.Prime 791453129 :=
  lucasRow (root := 3) (factors := [(2, 3), (98931641, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_98931641, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_3709 : Nat.Prime 3709 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 2), (103, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_103, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_13233713 : Nat.Prime 13233713 :=
  lucasRow (root := 3) (factors := [(2, 4), (223, 1), (3709, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_223, List.forall_mem_cons.mpr ⟨prime_3709, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_794022781 : Nat.Prime 794022781 :=
  lucasRow (root := 6) (factors := [(2, 2), (3, 1), (5, 1), (13233713, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_13233713, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_69149 : Nat.Prime 69149 :=
  lucasRow (root := 2) (factors := [(2, 2), (59, 1), (293, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_59, List.forall_mem_cons.mpr ⟨prime_293, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_553193 : Nat.Prime 553193 :=
  lucasRow (root := 3) (factors := [(2, 3), (69149, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_69149, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_11063861 : Nat.Prime 11063861 :=
  lucasRow (root := 3) (factors := [(2, 2), (5, 1), (553193, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_553193, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_796597993 : Nat.Prime 796597993 :=
  lucasRow (root := 15) (factors := [(2, 3), (3, 2), (11063861, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_11063861, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_2939 : Nat.Prime 2939 :=
  lucasRow (root := 2) (factors := [(2, 1), (13, 1), (113, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_113, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_19423 : Nat.Prime 19423 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 2), (13, 1), (83, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_83, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_799178759 : Nat.Prime 799178759 :=
  lucasRow (root := 7) (factors := [(2, 1), (7, 1), (2939, 1), (19423, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_2939, List.forall_mem_cons.mpr ⟨prime_19423, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_2969 : Nat.Prime 2969 :=
  lucasRow (root := 3) (factors := [(2, 3), (7, 1), (53, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_53, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_5939 : Nat.Prime 5939 :=
  lucasRow (root := 2) (factors := [(2, 1), (2969, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_2969, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_7423751 : Nat.Prime 7423751 :=
  lucasRow (root := 11) (factors := [(2, 1), (5, 4), (5939, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_5939, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_801765109 : Nat.Prime 801765109 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 3), (7423751, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7423751, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_804357053 : Nat.Prime 804357053 :=
  lucasRow (root := 2) (factors := [(2, 2), (113, 1), (349, 1), (5099, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_113, List.forall_mem_cons.mpr ⟨prime_349, List.forall_mem_cons.mpr ⟨prime_5099, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_525361 : Nat.Prime 525361 :=
  lucasRow (root := 13) (factors := [(2, 4), (3, 1), (5, 1), (11, 1), (199, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_199, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_134492417 : Nat.Prime 134492417 :=
  lucasRow (root := 3) (factors := [(2, 8), (525361, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_525361, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_806954503 : Nat.Prime 806954503 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (134492417, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_134492417, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_1257077 : Nat.Prime 1257077 :=
  lucasRow (root := 2) (factors := [(2, 2), (131, 1), (2399, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_131, List.forall_mem_cons.mpr ⟨prime_2399, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_809557589 : Nat.Prime 809557589 :=
  lucasRow (root := 2) (factors := [(2, 2), (7, 1), (23, 1), (1257077, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_23, List.forall_mem_cons.mpr ⟨prime_1257077, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_203041567 : Nat.Prime 203041567 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 5), (7, 1), (13, 1), (4591, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_4591, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_812166269 : Nat.Prime 812166269 :=
  lucasRow (root := 2) (factors := [(2, 2), (203041567, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_203041567, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_881 : Nat.Prime 881 :=
  lucasRow (root := 3) (factors := [(2, 4), (5, 1), (11, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_21019 : Nat.Prime 21019 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 1), (31, 1), (113, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_31, List.forall_mem_cons.mpr ⟨prime_113, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_814780517 : Nat.Prime 814780517 :=
  lucasRow (root := 2) (factors := [(2, 2), (11, 1), (881, 1), (21019, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_881, List.forall_mem_cons.mpr ⟨prime_21019, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_1433 : Nat.Prime 1433 :=
  lucasRow (root := 3) (factors := [(2, 3), (179, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_179, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_408700199 : Nat.Prime 408700199 :=
  lucasRow (root := 13) (factors := [(2, 1), (59, 1), (1433, 1), (2417, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_59, List.forall_mem_cons.mpr ⟨prime_1433, List.forall_mem_cons.mpr ⟨prime_2417, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_817400399 : Nat.Prime 817400399 :=
  lucasRow (root := 7) (factors := [(2, 1), (408700199, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_408700199, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_2593 : Nat.Prime 2593 :=
  lucasRow (root := 7) (factors := [(2, 5), (3, 4)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_820025879 : Nat.Prime 820025879 :=
  lucasRow (root := 14) (factors := [(2, 1), (7, 3), (461, 1), (2593, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_461, List.forall_mem_cons.mpr ⟨prime_2593, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_105199 : Nat.Prime 105199 :=
  lucasRow (root := 6) (factors := [(2, 1), (3, 1), (89, 1), (197, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_89, List.forall_mem_cons.mpr ⟨prime_197, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_1051991 : Nat.Prime 1051991 :=
  lucasRow (root := 17) (factors := [(2, 1), (5, 1), (105199, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_105199, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_822656963 : Nat.Prime 822656963 :=
  lucasRow (root := 2) (factors := [(2, 1), (17, 1), (23, 1), (1051991, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_cons.mpr ⟨prime_23, List.forall_mem_cons.mpr ⟨prime_1051991, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_3673 : Nat.Prime 3673 :=
  lucasRow (root := 5) (factors := [(2, 3), (3, 3), (17, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_825293717 : Nat.Prime 825293717 :=
  lucasRow (root := 2) (factors := [(2, 2), (13, 1), (29, 1), (149, 1), (3673, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_29, List.forall_mem_cons.mpr ⟨prime_149, List.forall_mem_cons.mpr ⟨prime_3673, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_258407 : Nat.Prime 258407 :=
  lucasRow (root := 5) (factors := [(2, 1), (47, 1), (2749, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_47, List.forall_mem_cons.mpr ⟨prime_2749, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_827936029 : Nat.Prime 827936029 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 2), (89, 1), (258407, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_89, List.forall_mem_cons.mpr ⟨prime_258407, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_1977581 : Nat.Prime 1977581 :=
  lucasRow (root := 2) (factors := [(2, 2), (5, 1), (11, 1), (89, 1), (101, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_89, List.forall_mem_cons.mpr ⟨prime_101, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_830584021 : Nat.Prime 830584021 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 1), (5, 1), (7, 1), (1977581, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_1977581, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_1885153 : Nat.Prime 1885153 :=
  lucasRow (root := 10) (factors := [(2, 5), (3, 1), (73, 1), (269, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_73, List.forall_mem_cons.mpr ⟨prime_269, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_833237627 : Nat.Prime 833237627 :=
  lucasRow (root := 2) (factors := [(2, 1), (13, 1), (17, 1), (1885153, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_cons.mpr ⟨prime_1885153, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_6829 : Nat.Prime 6829 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 1), (569, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_569, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_835896917 : Nat.Prime 835896917 :=
  lucasRow (root := 2) (factors := [(2, 2), (71, 1), (431, 1), (6829, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_71, List.forall_mem_cons.mpr ⟨prime_431, List.forall_mem_cons.mpr ⟨prime_6829, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_10957 : Nat.Prime 10957 :=
  lucasRow (root := 5) (factors := [(2, 2), (3, 1), (11, 1), (83, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_83, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_1161443 : Nat.Prime 1161443 :=
  lucasRow (root := 2) (factors := [(2, 1), (53, 1), (10957, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_53, List.forall_mem_cons.mpr ⟨prime_10957, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_838561847 : Nat.Prime 838561847 :=
  lucasRow (root := 5) (factors := [(2, 1), (19, 2), (1161443, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_cons.mpr ⟨prime_1161443, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_42307 : Nat.Prime 42307 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (11, 1), (641, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_641, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_841232389 : Nat.Prime 841232389 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 1), (1657, 1), (42307, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_1657, List.forall_mem_cons.mpr ⟨prime_42307, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_15661 : Nat.Prime 15661 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 3), (5, 1), (29, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_29, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_843908647 : Nat.Prime 843908647 :=
  lucasRow (root := 6) (factors := [(2, 1), (3, 1), (7, 1), (1283, 1), (15661, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_1283, List.forall_mem_cons.mpr ⟨prime_15661, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_17467 : Nat.Prime 17467 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (41, 1), (71, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_41, List.forall_mem_cons.mpr ⟨prime_71, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_846590557 : Nat.Prime 846590557 :=
  lucasRow (root := 5) (factors := [(2, 2), (3, 1), (7, 1), (577, 1), (17467, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_577, List.forall_mem_cons.mpr ⟨prime_17467, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_24978769 : Nat.Prime 24978769 :=
  lucasRow (root := 11) (factors := [(2, 4), (3, 1), (19, 1), (61, 1), (449, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_cons.mpr ⟨prime_61, List.forall_mem_cons.mpr ⟨prime_449, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_849278147 : Nat.Prime 849278147 :=
  lucasRow (root := 2) (factors := [(2, 1), (17, 1), (24978769, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_cons.mpr ⟨prime_24978769, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_83773 : Nat.Prime 83773 :=
  lucasRow (root := 5) (factors := [(2, 2), (3, 2), (13, 1), (179, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_179, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_851971411 : Nat.Prime 851971411 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 2), (5, 1), (113, 1), (83773, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_113, List.forall_mem_cons.mpr ⟨prime_83773, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_23269 : Nat.Prime 23269 :=
  lucasRow (root := 6) (factors := [(2, 2), (3, 1), (7, 1), (277, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_277, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_854670371 : Nat.Prime 854670371 :=
  lucasRow (root := 2) (factors := [(2, 1), (5, 1), (3673, 1), (23269, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_3673, List.forall_mem_cons.mpr ⟨prime_23269, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_10091 : Nat.Prime 10091 :=
  lucasRow (root := 2) (factors := [(2, 1), (5, 1), (1009, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_1009, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_20183 : Nat.Prime 20183 :=
  lucasRow (root := 5) (factors := [(2, 1), (10091, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_10091, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_726589 : Nat.Prime 726589 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 2), (20183, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_20183, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_857375021 : Nat.Prime 857375021 :=
  lucasRow (root := 2) (factors := [(2, 2), (5, 1), (59, 1), (726589, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_59, List.forall_mem_cons.mpr ⟨prime_726589, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_860085377 : Nat.Prime 860085377 :=
  lucasRow (root := 3) (factors := [(2, 7), (1511, 1), (4447, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_1511, List.forall_mem_cons.mpr ⟨prime_4447, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_34211 : Nat.Prime 34211 :=
  lucasRow (root := 2) (factors := [(2, 1), (5, 1), (11, 1), (311, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_311, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_862801421 : Nat.Prime 862801421 :=
  lucasRow (root := 2) (factors := [(2, 2), (5, 1), (13, 1), (97, 1), (34211, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_97, List.forall_mem_cons.mpr ⟨prime_34211, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_865523179 : Nat.Prime 865523179 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 3), (13, 1), (43, 1), (53, 1), (541, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_43, List.forall_mem_cons.mpr ⟨prime_53, List.forall_mem_cons.mpr ⟨prime_541, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_23899 : Nat.Prime 23899 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 1), (7, 1), (569, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_569, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_868250671 : Nat.Prime 868250671 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (5, 1), (7, 1), (173, 1), (23899, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_173, List.forall_mem_cons.mpr ⟨prime_23899, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_2982821 : Nat.Prime 2982821 :=
  lucasRow (root := 10) (factors := [(2, 2), (5, 1), (17, 1), (31, 1), (283, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_cons.mpr ⟨prime_31, List.forall_mem_cons.mpr ⟨prime_283, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_5965643 : Nat.Prime 5965643 :=
  lucasRow (root := 2) (factors := [(2, 1), (2982821, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_2982821, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_870983879 : Nat.Prime 870983879 :=
  lucasRow (root := 17) (factors := [(2, 1), (73, 1), (5965643, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_73, List.forall_mem_cons.mpr ⟨prime_5965643, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_1577117 : Nat.Prime 1577117 :=
  lucasRow (root := 2) (factors := [(2, 2), (419, 1), (941, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_419, List.forall_mem_cons.mpr ⟨prime_941, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_873722819 : Nat.Prime 873722819 :=
  lucasRow (root := 2) (factors := [(2, 1), (277, 1), (1577117, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_277, List.forall_mem_cons.mpr ⟨prime_1577117, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_4409 : Nat.Prime 4409 :=
  lucasRow (root := 3) (factors := [(2, 3), (19, 1), (29, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_cons.mpr ⟨prime_29, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_8819 : Nat.Prime 8819 :=
  lucasRow (root := 2) (factors := [(2, 1), (4409, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_4409, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_876467497 : Nat.Prime 876467497 :=
  lucasRow (root := 5) (factors := [(2, 3), (3, 1), (41, 1), (101, 1), (8819, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_41, List.forall_mem_cons.mpr ⟨prime_101, List.forall_mem_cons.mpr ⟨prime_8819, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_61261 : Nat.Prime 61261 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 1), (5, 1), (1021, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_1021, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_19113433 : Nat.Prime 19113433 :=
  lucasRow (root := 10) (factors := [(2, 3), (3, 1), (13, 1), (61261, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_61261, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_879217919 : Nat.Prime 879217919 :=
  lucasRow (root := 13) (factors := [(2, 1), (23, 1), (19113433, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_23, List.forall_mem_cons.mpr ⟨prime_19113433, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_23557 : Nat.Prime 23557 :=
  lucasRow (root := 5) (factors := [(2, 2), (3, 1), (13, 1), (151, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_151, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_881974081 : Nat.Prime 881974081 :=
  lucasRow (root := 11) (factors := [(2, 6), (3, 2), (5, 1), (13, 1), (23557, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_23557, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_884736011 : Nat.Prime 884736011 :=
  lucasRow (root := 2) (factors := [(2, 1), (5, 1), (79, 1), (83, 1), (103, 1), (131, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_79, List.forall_mem_cons.mpr ⟨prime_83, List.forall_mem_cons.mpr ⟨prime_103, List.forall_mem_cons.mpr ⟨prime_131, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_647 : Nat.Prime 647 :=
  lucasRow (root := 5) (factors := [(2, 1), (17, 1), (19, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_1041671 : Nat.Prime 1041671 :=
  lucasRow (root := 7) (factors := [(2, 1), (5, 1), (7, 1), (23, 1), (647, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_23, List.forall_mem_cons.mpr ⟨prime_647, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_887503693 : Nat.Prime 887503693 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 1), (71, 1), (1041671, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_71, List.forall_mem_cons.mpr ⟨prime_1041671, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_517603 : Nat.Prime 517603 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (281, 1), (307, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_281, List.forall_mem_cons.mpr ⟨prime_307, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_890277161 : Nat.Prime 890277161 :=
  lucasRow (root := 3) (factors := [(2, 3), (5, 1), (43, 1), (517603, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_43, List.forall_mem_cons.mpr ⟨prime_517603, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_148842731 : Nat.Prime 148842731 :=
  lucasRow (root := 2) (factors := [(2, 1), (5, 1), (127, 1), (233, 1), (503, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_127, List.forall_mem_cons.mpr ⟨prime_233, List.forall_mem_cons.mpr ⟨prime_503, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_893056387 : Nat.Prime 893056387 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 1), (148842731, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_148842731, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_20693 : Nat.Prime 20693 :=
  lucasRow (root := 2) (factors := [(2, 2), (7, 1), (739, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_739, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_895841357 : Nat.Prime 895841357 :=
  lucasRow (root := 2) (factors := [(2, 2), (79, 1), (137, 1), (20693, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_79, List.forall_mem_cons.mpr ⟨prime_137, List.forall_mem_cons.mpr ⟨prime_20693, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_8169383 : Nat.Prime 8169383 :=
  lucasRow (root := 5) (factors := [(2, 1), (13, 1), (223, 1), (1409, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_223, List.forall_mem_cons.mpr ⟨prime_1409, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_898632131 : Nat.Prime 898632131 :=
  lucasRow (root := 2) (factors := [(2, 1), (5, 1), (11, 1), (8169383, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_8169383, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_79999 : Nat.Prime 79999 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (67, 1), (199, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_67, List.forall_mem_cons.mpr ⟨prime_199, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_901428733 : Nat.Prime 901428733 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 2), (313, 1), (79999, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_313, List.forall_mem_cons.mpr ⟨prime_79999, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_5279 : Nat.Prime 5279 :=
  lucasRow (root := 7) (factors := [(2, 1), (7, 1), (13, 1), (29, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_29, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_10559 : Nat.Prime 10559 :=
  lucasRow (root := 23) (factors := [(2, 1), (5279, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5279, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_1668323 : Nat.Prime 1668323 :=
  lucasRow (root := 2) (factors := [(2, 1), (79, 1), (10559, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_79, List.forall_mem_cons.mpr ⟨prime_10559, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_904231067 : Nat.Prime 904231067 :=
  lucasRow (root := 2) (factors := [(2, 1), (271, 1), (1668323, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_271, List.forall_mem_cons.mpr ⟨prime_1668323, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_1704961 : Nat.Prime 1704961 :=
  lucasRow (root := 7) (factors := [(2, 10), (3, 2), (5, 1), (37, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_37, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_907039253 : Nat.Prime 907039253 :=
  lucasRow (root := 2) (factors := [(2, 2), (7, 1), (19, 1), (1704961, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_cons.mpr ⟨prime_1704961, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_52837 : Nat.Prime 52837 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 1), (7, 1), (17, 1), (37, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_cons.mpr ⟨prime_37, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_11095771 : Nat.Prime 11095771 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 1), (5, 1), (7, 1), (52837, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_52837, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_909853223 : Nat.Prime 909853223 :=
  lucasRow (root := 5) (factors := [(2, 1), (41, 1), (11095771, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_41, List.forall_mem_cons.mpr ⟨prime_11095771, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_3373 : Nat.Prime 3373 :=
  lucasRow (root := 5) (factors := [(2, 2), (3, 1), (281, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_281, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_3469 : Nat.Prime 3469 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 1), (17, 2)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_912673087 : Nat.Prime 912673087 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (13, 1), (3373, 1), (3469, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_3373, List.forall_mem_cons.mpr ⟨prime_3469, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_1609 : Nat.Prime 1609 :=
  lucasRow (root := 7) (factors := [(2, 3), (3, 1), (67, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_67, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_93323 : Nat.Prime 93323 :=
  lucasRow (root := 2) (factors := [(2, 1), (29, 1), (1609, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_29, List.forall_mem_cons.mpr ⟨prime_1609, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_915498631 : Nat.Prime 915498631 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 2), (5, 1), (109, 1), (93323, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_109, List.forall_mem_cons.mpr ⟨prime_93323, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_918330053 : Nat.Prime 918330053 :=
  lucasRow (root := 2) (factors := [(2, 2), (157, 1), (439, 1), (3331, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_157, List.forall_mem_cons.mpr ⟨prime_439, List.forall_mem_cons.mpr ⟨prime_3331, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_18043 : Nat.Prime 18043 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 1), (31, 1), (97, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_31, List.forall_mem_cons.mpr ⟨prime_97, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_921167323 : Nat.Prime 921167323 :=
  lucasRow (root := 5) (factors := [(2, 1), (3, 1), (67, 1), (127, 1), (18043, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_67, List.forall_mem_cons.mpr ⟨prime_127, List.forall_mem_cons.mpr ⟨prime_18043, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_2610199 : Nat.Prime 2610199 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 3), (48337, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_48337, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_924010447 : Nat.Prime 924010447 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (59, 1), (2610199, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_59, List.forall_mem_cons.mpr ⟨prime_2610199, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_949651 : Nat.Prime 949651 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 1), (5, 2), (13, 1), (487, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_487, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_926859377 : Nat.Prime 926859377 :=
  lucasRow (root := 3) (factors := [(2, 4), (61, 1), (949651, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_61, List.forall_mem_cons.mpr ⟨prime_949651, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_1721693 : Nat.Prime 1721693 :=
  lucasRow (root := 2) (factors := [(2, 2), (7, 1), (17, 1), (3617, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_cons.mpr ⟨prime_3617, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_929714221 : Nat.Prime 929714221 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 3), (5, 1), (1721693, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_1721693, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_6217 : Nat.Prime 6217 :=
  lucasRow (root := 5) (factors := [(2, 3), (3, 1), (7, 1), (37, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_37, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_37501 : Nat.Prime 37501 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 1), (5, 5)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_932574869 : Nat.Prime 932574869 :=
  lucasRow (root := 2) (factors := [(2, 2), (6217, 1), (37501, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_6217, List.forall_mem_cons.mpr ⟨prime_37501, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_2389 : Nat.Prime 2389 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 1), (199, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_199, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_310571 : Nat.Prime 310571 :=
  lucasRow (root := 2) (factors := [(2, 1), (5, 1), (13, 1), (2389, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_2389, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_621143 : Nat.Prime 621143 :=
  lucasRow (root := 5) (factors := [(2, 1), (310571, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_310571, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_935441359 : Nat.Prime 935441359 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (251, 1), (621143, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_251, List.forall_mem_cons.mpr ⟨prime_621143, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_4483 : Nat.Prime 4483 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 3), (83, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_83, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_242083 : Nat.Prime 242083 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 3), (4483, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_4483, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_27597463 : Nat.Prime 27597463 :=
  lucasRow (root := 5) (factors := [(2, 1), (3, 1), (19, 1), (242083, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_cons.mpr ⟨prime_242083, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_938313743 : Nat.Prime 938313743 :=
  lucasRow (root := 5) (factors := [(2, 1), (17, 1), (27597463, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_cons.mpr ⟨prime_27597463, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_950699 : Nat.Prime 950699 :=
  lucasRow (root := 2) (factors := [(2, 1), (7, 2), (89, 1), (109, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_89, List.forall_mem_cons.mpr ⟨prime_109, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_941192011 : Nat.Prime 941192011 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 2), (5, 1), (11, 1), (950699, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_950699, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_894011 : Nat.Prime 894011 :=
  lucasRow (root := 2) (factors := [(2, 1), (5, 1), (13, 2), (23, 2)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_23, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_1788023 : Nat.Prime 1788023 :=
  lucasRow (root := 5) (factors := [(2, 1), (894011, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_894011, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_42912553 : Nat.Prime 42912553 :=
  lucasRow (root := 7) (factors := [(2, 3), (3, 1), (1788023, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_1788023, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_944076167 : Nat.Prime 944076167 :=
  lucasRow (root := 5) (factors := [(2, 1), (11, 1), (42912553, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_42912553, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_31565539 : Nat.Prime 31565539 :=
  lucasRow (root := 11) (factors := [(2, 1), (3, 4), (271, 1), (719, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_271, List.forall_mem_cons.mpr ⟨prime_719, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_946966171 : Nat.Prime 946966171 :=
  lucasRow (root := 10) (factors := [(2, 1), (3, 1), (5, 1), (31565539, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_31565539, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_11777 : Nat.Prime 11777 :=
  lucasRow (root := 3) (factors := [(2, 9), (23, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_23, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_949862159 : Nat.Prime 949862159 :=
  lucasRow (root := 7) (factors := [(2, 1), (7, 2), (823, 1), (11777, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_823, List.forall_mem_cons.mpr ⟨prime_11777, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_2447 : Nat.Prime 2447 :=
  lucasRow (root := 5) (factors := [(2, 1), (1223, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_1223, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_952763921 : Nat.Prime 952763921 :=
  lucasRow (root := 3) (factors := [(2, 4), (5, 1), (31, 1), (157, 1), (2447, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_31, List.forall_mem_cons.mpr ⟨prime_157, List.forall_mem_cons.mpr ⟨prime_2447, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_955671653 : Nat.Prime 955671653 :=
  lucasRow (root := 2) (factors := [(2, 2), (13, 1), (19, 1), (67, 1), (14437, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_cons.mpr ⟨prime_67, List.forall_mem_cons.mpr ⟨prime_14437, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_479292659 : Nat.Prime 479292659 :=
  lucasRow (root := 2) (factors := [(2, 1), (13, 1), (2909, 1), (6337, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_2909, List.forall_mem_cons.mpr ⟨prime_6337, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_958585319 : Nat.Prime 958585319 :=
  lucasRow (root := 17) (factors := [(2, 1), (479292659, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_479292659, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_961504807 : Nat.Prime 961504807 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (67, 1), (997, 1), (2399, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_67, List.forall_mem_cons.mpr ⟨prime_997, List.forall_mem_cons.mpr ⟨prime_2399, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_5581 : Nat.Prime 5581 :=
  lucasRow (root := 6) (factors := [(2, 2), (3, 2), (5, 1), (31, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_31, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_964430287 : Nat.Prime 964430287 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (83, 1), (347, 1), (5581, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_83, List.forall_mem_cons.mpr ⟨prime_347, List.forall_mem_cons.mpr ⟨prime_5581, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_11119 : Nat.Prime 11119 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (17, 1), (109, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_cons.mpr ⟨prime_109, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_111191 : Nat.Prime 111191 :=
  lucasRow (root := 17) (factors := [(2, 1), (5, 1), (11119, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_11119, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_967361701 : Nat.Prime 967361701 :=
  lucasRow (root := 6) (factors := [(2, 2), (3, 1), (5, 2), (29, 1), (111191, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_29, List.forall_mem_cons.mpr ⟨prime_111191, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_2437 : Nat.Prime 2437 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 1), (7, 1), (29, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_29, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_9749 : Nat.Prime 9749 :=
  lucasRow (root := 2) (factors := [(2, 2), (2437, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_2437, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_1696327 : Nat.Prime 1696327 :=
  lucasRow (root := 5) (factors := [(2, 1), (3, 1), (29, 1), (9749, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_29, List.forall_mem_cons.mpr ⟨prime_9749, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_485149523 : Nat.Prime 485149523 :=
  lucasRow (root := 2) (factors := [(2, 1), (11, 1), (13, 1), (1696327, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_1696327, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_970299047 : Nat.Prime 970299047 :=
  lucasRow (root := 5) (factors := [(2, 1), (485149523, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_485149523, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_399197 : Nat.Prime 399197 :=
  lucasRow (root := 2) (factors := [(2, 2), (7, 1), (53, 1), (269, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_53, List.forall_mem_cons.mpr ⟨prime_269, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_973242287 : Nat.Prime 973242287 :=
  lucasRow (root := 5) (factors := [(2, 1), (23, 1), (53, 1), (399197, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_23, List.forall_mem_cons.mpr ⟨prime_53, List.forall_mem_cons.mpr ⟨prime_399197, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_245521 : Nat.Prime 245521 :=
  lucasRow (root := 14) (factors := [(2, 4), (3, 2), (5, 1), (11, 1), (31, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_31, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_976191497 : Nat.Prime 976191497 :=
  lucasRow (root := 3) (factors := [(2, 3), (7, 1), (71, 1), (245521, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_71, List.forall_mem_cons.mpr ⟨prime_245521, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_985057 : Nat.Prime 985057 :=
  lucasRow (root := 5) (factors := [(2, 5), (3, 1), (31, 1), (331, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_31, List.forall_mem_cons.mpr ⟨prime_331, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_979146659 : Nat.Prime 979146659 :=
  lucasRow (root := 2) (factors := [(2, 1), (7, 1), (71, 1), (985057, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_71, List.forall_mem_cons.mpr ⟨prime_985057, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_113591 : Nat.Prime 113591 :=
  lucasRow (root := 7) (factors := [(2, 1), (5, 1), (37, 1), (307, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_37, List.forall_mem_cons.mpr ⟨prime_307, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_982107787 : Nat.Prime 982107787 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 1), (11, 1), (131, 1), (113591, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_131, List.forall_mem_cons.mpr ⟨prime_113591, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_2239 : Nat.Prime 2239 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (373, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_373, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_73327 : Nat.Prime 73327 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (11, 2), (101, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_101, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_985074919 : Nat.Prime 985074919 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (2239, 1), (73327, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_2239, List.forall_mem_cons.mpr ⟨prime_73327, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_1811 : Nat.Prime 1811 :=
  lucasRow (root := 6) (factors := [(2, 1), (5, 1), (181, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_181, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_380311 : Nat.Prime 380311 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (5, 1), (7, 1), (1811, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_1811, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_988047979 : Nat.Prime 988047979 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 1), (433, 1), (380311, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_433, List.forall_mem_cons.mpr ⟨prime_380311, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_165171163 : Nat.Prime 165171163 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (13, 1), (31, 1), (83, 1), (823, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_31, List.forall_mem_cons.mpr ⟨prime_83, List.forall_mem_cons.mpr ⟨prime_823, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_991026979 : Nat.Prime 991026979 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 1), (165171163, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_165171163, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_941299 : Nat.Prime 941299 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 1), (19, 1), (23, 1), (359, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_cons.mpr ⟨prime_23, List.forall_mem_cons.mpr ⟨prime_359, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_3765197 : Nat.Prime 3765197 :=
  lucasRow (root := 2) (factors := [(2, 2), (941299, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_941299, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_994012009 : Nat.Prime 994012009 :=
  lucasRow (root := 34) (factors := [(2, 3), (3, 1), (11, 1), (3765197, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_3765197, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_211319 : Nat.Prime 211319 :=
  lucasRow (root := 11) (factors := [(2, 1), (19, 1), (67, 1), (83, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_cons.mpr ⟨prime_67, List.forall_mem_cons.mpr ⟨prime_83, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_997003043 : Nat.Prime 997003043 :=
  lucasRow (root := 2) (factors := [(2, 1), (7, 1), (337, 1), (211319, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_337, List.forall_mem_cons.mpr ⟨prime_211319, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_148721 : Nat.Prime 148721 :=
  lucasRow (root := 6) (factors := [(2, 4), (5, 1), (11, 1), (13, 2)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_500000003 : Nat.Prime 500000003 :=
  lucasRow (root := 2) (factors := [(2, 1), (41, 2), (148721, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_41, List.forall_mem_cons.mpr ⟨prime_148721, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_1000000007 : Nat.Prime 1000000007 :=
  lucasRow (root := 5) (factors := [(2, 1), (500000003, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_500000003, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_333667 : Nat.Prime 333667 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 3), (37, 1), (167, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_37, List.forall_mem_cons.mpr ⟨prime_167, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_1003003003 : Nat.Prime 1003003003 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 2), (167, 1), (333667, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_167, List.forall_mem_cons.mpr ⟨prime_333667, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_11353 : Nat.Prime 11353 :=
  lucasRow (root := 7) (factors := [(2, 3), (3, 1), (11, 1), (43, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_43, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_22153 : Nat.Prime 22153 :=
  lucasRow (root := 5) (factors := [(2, 3), (3, 1), (13, 1), (71, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_71, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_1006012037 : Nat.Prime 1006012037 :=
  lucasRow (root := 2) (factors := [(2, 2), (11353, 1), (22153, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_11353, List.forall_mem_cons.mpr ⟨prime_22153, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_6067 : Nat.Prime 6067 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 2), (337, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_337, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_1009027039 : Nat.Prime 1009027039 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (53, 1), (523, 1), (6067, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_53, List.forall_mem_cons.mpr ⟨prime_523, List.forall_mem_cons.mpr ⟨prime_6067, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_359137 : Nat.Prime 359137 :=
  lucasRow (root := 5) (factors := [(2, 5), (3, 2), (29, 1), (43, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_29, List.forall_mem_cons.mpr ⟨prime_43, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_1012048067 : Nat.Prime 1012048067 :=
  lucasRow (root := 2) (factors := [(2, 1), (1409, 1), (359137, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_1409, List.forall_mem_cons.mpr ⟨prime_359137, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_10613 : Nat.Prime 10613 :=
  lucasRow (root := 2) (factors := [(2, 2), (7, 1), (379, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_379, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_21227 : Nat.Prime 21227 :=
  lucasRow (root := 2) (factors := [(2, 1), (10613, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_10613, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_1015075141 : Nat.Prime 1015075141 :=
  lucasRow (root := 7) (factors := [(2, 2), (3, 1), (5, 1), (797, 1), (21227, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_797, List.forall_mem_cons.mpr ⟨prime_21227, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_33739 : Nat.Prime 33739 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 1), (5623, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5623, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_6207977 : Nat.Prime 6207977 :=
  lucasRow (root := 3) (factors := [(2, 3), (23, 1), (33739, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_23, List.forall_mem_cons.mpr ⟨prime_33739, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_1018108229 : Nat.Prime 1018108229 :=
  lucasRow (root := 2) (factors := [(2, 2), (41, 1), (6207977, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_41, List.forall_mem_cons.mpr ⟨prime_6207977, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_27539 : Nat.Prime 27539 :=
  lucasRow (root := 2) (factors := [(2, 1), (7, 2), (281, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_281, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_826171 : Nat.Prime 826171 :=
  lucasRow (root := 10) (factors := [(2, 1), (3, 1), (5, 1), (27539, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_27539, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_1021147357 : Nat.Prime 1021147357 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 1), (103, 1), (826171, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_103, List.forall_mem_cons.mpr ⟨prime_826171, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_18966529 : Nat.Prime 18966529 :=
  lucasRow (root := 11) (factors := [(2, 11), (3, 3), (7, 3)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_1024192567 : Nat.Prime 1024192567 :=
  lucasRow (root := 5) (factors := [(2, 1), (3, 3), (18966529, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_18966529, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_42197 : Nat.Prime 42197 :=
  lucasRow (root := 2) (factors := [(2, 2), (7, 1), (11, 1), (137, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_137, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_1027243769 : Nat.Prime 1027243769 :=
  lucasRow (root := 3) (factors := [(2, 3), (17, 1), (179, 1), (42197, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_cons.mpr ⟨prime_179, List.forall_mem_cons.mpr ⟨prime_42197, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_75869 : Nat.Prime 75869 :=
  lucasRow (root := 2) (factors := [(2, 2), (13, 1), (1459, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_1459, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_1030301021 : Nat.Prime 1030301021 :=
  lucasRow (root := 3) (factors := [(2, 2), (5, 1), (7, 1), (97, 1), (75869, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_97, List.forall_mem_cons.mpr ⟨prime_75869, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_1033364333 : Nat.Prime 1033364333 :=
  lucasRow (root := 2) (factors := [(2, 2), (7, 3), (11, 1), (13, 1), (23, 1), (229, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_23, List.forall_mem_cons.mpr ⟨prime_229, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_172738957 : Nat.Prime 172738957 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 1), (13, 2), (19, 1), (4483, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_13, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_cons.mpr ⟨prime_4483, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_1036433743 : Nat.Prime 1036433743 :=
  lucasRow (root := 6) (factors := [(2, 1), (3, 1), (172738957, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_172738957, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_3917 : Nat.Prime 3917 :=
  lucasRow (root := 2) (factors := [(2, 2), (11, 1), (89, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_89, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_10607237 : Nat.Prime 10607237 :=
  lucasRow (root := 2) (factors := [(2, 2), (677, 1), (3917, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_677, List.forall_mem_cons.mpr ⟨prime_3917, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_1039509227 : Nat.Prime 1039509227 :=
  lucasRow (root := 2) (factors := [(2, 1), (7, 2), (10607237, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_10607237, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_1321 : Nat.Prime 1321 :=
  lucasRow (root := 13) (factors := [(2, 3), (3, 1), (5, 1), (11, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_7927 : Nat.Prime 7927 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 1), (1321, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_1321, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_1042590749 : Nat.Prime 1042590749 :=
  lucasRow (root := 2) (factors := [(2, 2), (131, 1), (251, 1), (7927, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_131, List.forall_mem_cons.mpr ⟨prime_251, List.forall_mem_cons.mpr ⟨prime_7927, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_2851 : Nat.Prime 2851 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 1), (5, 2), (19, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_522839189 : Nat.Prime 522839189 :=
  lucasRow (root := 2) (factors := [(2, 2), (19, 2), (127, 1), (2851, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_cons.mpr ⟨prime_127, List.forall_mem_cons.mpr ⟨prime_2851, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_1045678379 : Nat.Prime 1045678379 :=
  lucasRow (root := 2) (factors := [(2, 1), (522839189, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_522839189, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_1048772099 : Nat.Prime 1048772099 :=
  lucasRow (root := 2) (factors := [(2, 1), (11, 3), (31, 1), (71, 1), (179, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_31, List.forall_mem_cons.mpr ⟨prime_71, List.forall_mem_cons.mpr ⟨prime_179, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_8929 : Nat.Prime 8929 :=
  lucasRow (root := 11) (factors := [(2, 5), (3, 2), (31, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_31, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_9817 : Nat.Prime 9817 :=
  lucasRow (root := 5) (factors := [(2, 3), (3, 1), (409, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_409, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_1051871917 : Nat.Prime 1051871917 :=
  lucasRow (root := 5) (factors := [(2, 2), (3, 1), (8929, 1), (9817, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_8929, List.forall_mem_cons.mpr ⟨prime_9817, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_329269 : Nat.Prime 329269 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 1), (23, 1), (1193, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_23, List.forall_mem_cons.mpr ⟨prime_1193, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_1054977877 : Nat.Prime 1054977877 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 2), (89, 1), (329269, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_89, List.forall_mem_cons.mpr ⟨prime_329269, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_6571 : Nat.Prime 6571 :=
  lucasRow (root := 3) (factors := [(2, 1), (3, 2), (5, 1), (73, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_73, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_893657 : Nat.Prime 893657 :=
  lucasRow (root := 3) (factors := [(2, 3), (17, 1), (6571, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_cons.mpr ⟨prime_6571, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_1058089889 : Nat.Prime 1058089889 :=
  lucasRow (root := 3) (factors := [(2, 5), (37, 1), (893657, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_37, List.forall_mem_cons.mpr ⟨prime_893657, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_1889 : Nat.Prime 1889 :=
  lucasRow (root := 3) (factors := [(2, 5), (59, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_59, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_3779 : Nat.Prime 3779 :=
  lucasRow (root := 2) (factors := [(2, 1), (1889, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_1889, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_7559 : Nat.Prime 7559 :=
  lucasRow (root := 13) (factors := [(2, 1), (3779, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3779, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_1061208011 : Nat.Prime 1061208011 :=
  lucasRow (root := 2) (factors := [(2, 1), (5, 1), (101, 1), (139, 1), (7559, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_101, List.forall_mem_cons.mpr ⟨prime_139, List.forall_mem_cons.mpr ⟨prime_7559, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_347821 : Nat.Prime 347821 :=
  lucasRow (root := 2) (factors := [(2, 2), (3, 1), (5, 1), (11, 1), (17, 1), (31, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_cons.mpr ⟨prime_31, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_177388711 : Nat.Prime 177388711 :=
  lucasRow (root := 6) (factors := [(2, 1), (3, 1), (5, 1), (17, 1), (347821, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_17, List.forall_mem_cons.mpr ⟨prime_347821, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_1064332267 : Nat.Prime 1064332267 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 1), (177388711, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_177388711, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_1067462681 : Nat.Prime 1067462681 :=
  lucasRow (root := 3) (factors := [(2, 3), (5, 1), (31, 1), (389, 1), (2213, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_31, List.forall_mem_cons.mpr ⟨prime_389, List.forall_mem_cons.mpr ⟨prime_2213, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_1045507 : Nat.Prime 1045507 :=
  lucasRow (root := 5) (factors := [(2, 1), (3, 1), (7, 1), (11, 1), (31, 1), (73, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_31, List.forall_mem_cons.mpr ⟨prime_73, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_1070599169 : Nat.Prime 1070599169 :=
  lucasRow (root := 3) (factors := [(2, 10), (1045507, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_1045507, List.forall_mem_nil _⟩⟩) (by decide +kernel)

private theorem prime_2179 : Nat.Prime 2179 :=
  lucasRow (root := 7) (factors := [(2, 1), (3, 2), (11, 2)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_3033169 : Nat.Prime 3033169 :=
  lucasRow (root := 7) (factors := [(2, 4), (3, 1), (29, 1), (2179, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_29, List.forall_mem_cons.mpr ⟨prime_2179, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_1073741827 : Nat.Prime 1073741827 :=
  lucasRow (root := 2) (factors := [(2, 1), (3, 1), (59, 1), (3033169, 1)])
    (List.forall_mem_cons.mpr ⟨Nat.prime_two, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_59, List.forall_mem_cons.mpr ⟨prime_3033169, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem certified_1_16 : CertifiedRange 1 17 := by
  refine rangeCons 1 17 2 Nat.prime_two (by decide) (by decide) ?_
  refine rangeCons 2 17 11 prime_11 (by decide) (by decide) ?_
  refine rangeCons 3 17 29 prime_29 (by decide) (by decide) ?_
  refine rangeCons 4 17 67 prime_67 (by decide) (by decide) ?_
  refine rangeCons 5 17 127 prime_127 (by decide) (by decide) ?_
  refine rangeCons 6 17 223 prime_223 (by decide) (by decide) ?_
  refine rangeCons 7 17 347 prime_347 (by decide) (by decide) ?_
  refine rangeCons 8 17 521 prime_521 (by decide) (by decide) ?_
  refine rangeCons 9 17 733 prime_733 (by decide) (by decide) ?_
  refine rangeCons 10 17 1009 prime_1009 (by decide) (by decide) ?_
  refine rangeCons 11 17 1361 prime_1361 (by decide) (by decide) ?_
  refine rangeCons 12 17 1733 prime_1733 (by decide) (by decide) ?_
  refine rangeCons 13 17 2203 prime_2203 (by decide) (by decide) ?_
  refine rangeCons 14 17 2749 prime_2749 (by decide) (by decide) ?_
  refine rangeCons 15 17 3389 prime_3389 (by decide) (by decide) ?_
  refine rangeCons 16 17 4099 prime_4099 (by decide) (by decide) ?_
  exact rangeEmpty 17

private theorem certified_17_32 : CertifiedRange 17 33 := by
  refine rangeCons 17 33 4919 prime_4919 (by decide) (by decide) ?_
  refine rangeCons 18 33 5839 prime_5839 (by decide) (by decide) ?_
  refine rangeCons 19 33 6863 prime_6863 (by decide) (by decide) ?_
  refine rangeCons 20 33 8009 prime_8009 (by decide) (by decide) ?_
  refine rangeCons 21 33 9277 prime_9277 (by decide) (by decide) ?_
  refine rangeCons 22 33 10651 prime_10651 (by decide) (by decide) ?_
  refine rangeCons 23 33 12197 prime_12197 (by decide) (by decide) ?_
  refine rangeCons 24 33 13829 prime_13829 (by decide) (by decide) ?_
  refine rangeCons 25 33 15629 prime_15629 (by decide) (by decide) ?_
  refine rangeCons 26 33 17579 prime_17579 (by decide) (by decide) ?_
  refine rangeCons 27 33 19687 prime_19687 (by decide) (by decide) ?_
  refine rangeCons 28 33 21961 prime_21961 (by decide) (by decide) ?_
  refine rangeCons 29 33 24391 prime_24391 (by decide) (by decide) ?_
  refine rangeCons 30 33 27011 prime_27011 (by decide) (by decide) ?_
  refine rangeCons 31 33 29803 prime_29803 (by decide) (by decide) ?_
  refine rangeCons 32 33 32771 prime_32771 (by decide) (by decide) ?_
  exact rangeEmpty 33

private theorem certified_33_48 : CertifiedRange 33 49 := by
  refine rangeCons 33 49 35951 prime_35951 (by decide) (by decide) ?_
  refine rangeCons 34 49 39313 prime_39313 (by decide) (by decide) ?_
  refine rangeCons 35 49 42899 prime_42899 (by decide) (by decide) ?_
  refine rangeCons 36 49 46663 prime_46663 (by decide) (by decide) ?_
  refine rangeCons 37 49 50671 prime_50671 (by decide) (by decide) ?_
  refine rangeCons 38 49 54877 prime_54877 (by decide) (by decide) ?_
  refine rangeCons 39 49 59333 prime_59333 (by decide) (by decide) ?_
  refine rangeCons 40 49 64007 prime_64007 (by decide) (by decide) ?_
  refine rangeCons 41 49 68927 prime_68927 (by decide) (by decide) ?_
  refine rangeCons 42 49 74093 prime_74093 (by decide) (by decide) ?_
  refine rangeCons 43 49 79531 prime_79531 (by decide) (by decide) ?_
  refine rangeCons 44 49 85193 prime_85193 (by decide) (by decide) ?_
  refine rangeCons 45 49 91127 prime_91127 (by decide) (by decide) ?_
  refine rangeCons 46 49 97367 prime_97367 (by decide) (by decide) ?_
  refine rangeCons 47 49 103837 prime_103837 (by decide) (by decide) ?_
  refine rangeCons 48 49 110597 prime_110597 (by decide) (by decide) ?_
  exact rangeEmpty 49

private theorem certified_49_64 : CertifiedRange 49 65 := by
  refine rangeCons 49 65 117659 prime_117659 (by decide) (by decide) ?_
  refine rangeCons 50 65 125003 prime_125003 (by decide) (by decide) ?_
  refine rangeCons 51 65 132661 prime_132661 (by decide) (by decide) ?_
  refine rangeCons 52 65 140611 prime_140611 (by decide) (by decide) ?_
  refine rangeCons 53 65 148891 prime_148891 (by decide) (by decide) ?_
  refine rangeCons 54 65 157477 prime_157477 (by decide) (by decide) ?_
  refine rangeCons 55 65 166393 prime_166393 (by decide) (by decide) ?_
  refine rangeCons 56 65 175621 prime_175621 (by decide) (by decide) ?_
  refine rangeCons 57 65 185221 prime_185221 (by decide) (by decide) ?_
  refine rangeCons 58 65 195121 prime_195121 (by decide) (by decide) ?_
  refine rangeCons 59 65 205391 prime_205391 (by decide) (by decide) ?_
  refine rangeCons 60 65 216023 prime_216023 (by decide) (by decide) ?_
  refine rangeCons 61 65 226991 prime_226991 (by decide) (by decide) ?_
  refine rangeCons 62 65 238331 prime_238331 (by decide) (by decide) ?_
  refine rangeCons 63 65 250049 prime_250049 (by decide) (by decide) ?_
  refine rangeCons 64 65 262147 prime_262147 (by decide) (by decide) ?_
  exact rangeEmpty 65

private theorem certified_65_80 : CertifiedRange 65 81 := by
  refine rangeCons 65 81 274627 prime_274627 (by decide) (by decide) ?_
  refine rangeCons 66 81 287501 prime_287501 (by decide) (by decide) ?_
  refine rangeCons 67 81 300779 prime_300779 (by decide) (by decide) ?_
  refine rangeCons 68 81 314441 prime_314441 (by decide) (by decide) ?_
  refine rangeCons 69 81 328511 prime_328511 (by decide) (by decide) ?_
  refine rangeCons 70 81 343019 prime_343019 (by decide) (by decide) ?_
  refine rangeCons 71 81 357913 prime_357913 (by decide) (by decide) ?_
  refine rangeCons 72 81 373273 prime_373273 (by decide) (by decide) ?_
  refine rangeCons 73 81 389023 prime_389023 (by decide) (by decide) ?_
  refine rangeCons 74 81 405227 prime_405227 (by decide) (by decide) ?_
  refine rangeCons 75 81 421891 prime_421891 (by decide) (by decide) ?_
  refine rangeCons 76 81 438979 prime_438979 (by decide) (by decide) ?_
  refine rangeCons 77 81 456539 prime_456539 (by decide) (by decide) ?_
  refine rangeCons 78 81 474557 prime_474557 (by decide) (by decide) ?_
  refine rangeCons 79 81 493043 prime_493043 (by decide) (by decide) ?_
  refine rangeCons 80 81 512009 prime_512009 (by decide) (by decide) ?_
  exact rangeEmpty 81

private theorem certified_81_96 : CertifiedRange 81 97 := by
  refine rangeCons 81 97 531457 prime_531457 (by decide) (by decide) ?_
  refine rangeCons 82 97 551381 prime_551381 (by decide) (by decide) ?_
  refine rangeCons 83 97 571789 prime_571789 (by decide) (by decide) ?_
  refine rangeCons 84 97 592723 prime_592723 (by decide) (by decide) ?_
  refine rangeCons 85 97 614129 prime_614129 (by decide) (by decide) ?_
  refine rangeCons 86 97 636059 prime_636059 (by decide) (by decide) ?_
  refine rangeCons 87 97 658507 prime_658507 (by decide) (by decide) ?_
  refine rangeCons 88 97 681481 prime_681481 (by decide) (by decide) ?_
  refine rangeCons 89 97 704983 prime_704983 (by decide) (by decide) ?_
  refine rangeCons 90 97 729019 prime_729019 (by decide) (by decide) ?_
  refine rangeCons 91 97 753583 prime_753583 (by decide) (by decide) ?_
  refine rangeCons 92 97 778693 prime_778693 (by decide) (by decide) ?_
  refine rangeCons 93 97 804367 prime_804367 (by decide) (by decide) ?_
  refine rangeCons 94 97 830587 prime_830587 (by decide) (by decide) ?_
  refine rangeCons 95 97 857407 prime_857407 (by decide) (by decide) ?_
  refine rangeCons 96 97 884743 prime_884743 (by decide) (by decide) ?_
  exact rangeEmpty 97

private theorem certified_97_112 : CertifiedRange 97 113 := by
  refine rangeCons 97 113 912727 prime_912727 (by decide) (by decide) ?_
  refine rangeCons 98 113 941201 prime_941201 (by decide) (by decide) ?_
  refine rangeCons 99 113 970303 prime_970303 (by decide) (by decide) ?_
  refine rangeCons 100 113 1000003 prime_1000003 (by decide) (by decide) ?_
  refine rangeCons 101 113 1030307 prime_1030307 (by decide) (by decide) ?_
  refine rangeCons 102 113 1061227 prime_1061227 (by decide) (by decide) ?_
  refine rangeCons 103 113 1092731 prime_1092731 (by decide) (by decide) ?_
  refine rangeCons 104 113 1124867 prime_1124867 (by decide) (by decide) ?_
  refine rangeCons 105 113 1157627 prime_1157627 (by decide) (by decide) ?_
  refine rangeCons 106 113 1191019 prime_1191019 (by decide) (by decide) ?_
  refine rangeCons 107 113 1225061 prime_1225061 (by decide) (by decide) ?_
  refine rangeCons 108 113 1259737 prime_1259737 (by decide) (by decide) ?_
  refine rangeCons 109 113 1295033 prime_1295033 (by decide) (by decide) ?_
  refine rangeCons 110 113 1331023 prime_1331023 (by decide) (by decide) ?_
  refine rangeCons 111 113 1367647 prime_1367647 (by decide) (by decide) ?_
  refine rangeCons 112 113 1404937 prime_1404937 (by decide) (by decide) ?_
  exact rangeEmpty 113

private theorem certified_113_128 : CertifiedRange 113 129 := by
  refine rangeCons 113 129 1442899 prime_1442899 (by decide) (by decide) ?_
  refine rangeCons 114 129 1481551 prime_1481551 (by decide) (by decide) ?_
  refine rangeCons 115 129 1520879 prime_1520879 (by decide) (by decide) ?_
  refine rangeCons 116 129 1560901 prime_1560901 (by decide) (by decide) ?_
  refine rangeCons 117 129 1601617 prime_1601617 (by decide) (by decide) ?_
  refine rangeCons 118 129 1643039 prime_1643039 (by decide) (by decide) ?_
  refine rangeCons 119 129 1685171 prime_1685171 (by decide) (by decide) ?_
  refine rangeCons 120 129 1728017 prime_1728017 (by decide) (by decide) ?_
  refine rangeCons 121 129 1771607 prime_1771607 (by decide) (by decide) ?_
  refine rangeCons 122 129 1815859 prime_1815859 (by decide) (by decide) ?_
  refine rangeCons 123 129 1860869 prime_1860869 (by decide) (by decide) ?_
  refine rangeCons 124 129 1906627 prime_1906627 (by decide) (by decide) ?_
  refine rangeCons 125 129 1953151 prime_1953151 (by decide) (by decide) ?_
  refine rangeCons 126 129 2000381 prime_2000381 (by decide) (by decide) ?_
  refine rangeCons 127 129 2048413 prime_2048413 (by decide) (by decide) ?_
  refine rangeCons 128 129 2097169 prime_2097169 (by decide) (by decide) ?_
  exact rangeEmpty 129

private theorem certified_129_144 : CertifiedRange 129 145 := by
  refine rangeCons 129 145 2146691 prime_2146691 (by decide) (by decide) ?_
  refine rangeCons 130 145 2197021 prime_2197021 (by decide) (by decide) ?_
  refine rangeCons 131 145 2248117 prime_2248117 (by decide) (by decide) ?_
  refine rangeCons 132 145 2300003 prime_2300003 (by decide) (by decide) ?_
  refine rangeCons 133 145 2352641 prime_2352641 (by decide) (by decide) ?_
  refine rangeCons 134 145 2406121 prime_2406121 (by decide) (by decide) ?_
  refine rangeCons 135 145 2460397 prime_2460397 (by decide) (by decide) ?_
  refine rangeCons 136 145 2515477 prime_2515477 (by decide) (by decide) ?_
  refine rangeCons 137 145 2571409 prime_2571409 (by decide) (by decide) ?_
  refine rangeCons 138 145 2628077 prime_2628077 (by decide) (by decide) ?_
  refine rangeCons 139 145 2685629 prime_2685629 (by decide) (by decide) ?_
  refine rangeCons 140 145 2744003 prime_2744003 (by decide) (by decide) ?_
  refine rangeCons 141 145 2803253 prime_2803253 (by decide) (by decide) ?_
  refine rangeCons 142 145 2863291 prime_2863291 (by decide) (by decide) ?_
  refine rangeCons 143 145 2924209 prime_2924209 (by decide) (by decide) ?_
  refine rangeCons 144 145 2985991 prime_2985991 (by decide) (by decide) ?_
  exact rangeEmpty 145

private theorem certified_145_160 : CertifiedRange 145 161 := by
  refine rangeCons 145 161 3048629 prime_3048629 (by decide) (by decide) ?_
  refine rangeCons 146 161 3112141 prime_3112141 (by decide) (by decide) ?_
  refine rangeCons 147 161 3176533 prime_3176533 (by decide) (by decide) ?_
  refine rangeCons 148 161 3241801 prime_3241801 (by decide) (by decide) ?_
  refine rangeCons 149 161 3307973 prime_3307973 (by decide) (by decide) ?_
  refine rangeCons 150 161 3375007 prime_3375007 (by decide) (by decide) ?_
  refine rangeCons 151 161 3442963 prime_3442963 (by decide) (by decide) ?_
  refine rangeCons 152 161 3511817 prime_3511817 (by decide) (by decide) ?_
  refine rangeCons 153 161 3581579 prime_3581579 (by decide) (by decide) ?_
  refine rangeCons 154 161 3652279 prime_3652279 (by decide) (by decide) ?_
  refine rangeCons 155 161 3723893 prime_3723893 (by decide) (by decide) ?_
  refine rangeCons 156 161 3796451 prime_3796451 (by decide) (by decide) ?_
  refine rangeCons 157 161 3869917 prime_3869917 (by decide) (by decide) ?_
  refine rangeCons 158 161 3944329 prime_3944329 (by decide) (by decide) ?_
  refine rangeCons 159 161 4019689 prime_4019689 (by decide) (by decide) ?_
  refine rangeCons 160 161 4096013 prime_4096013 (by decide) (by decide) ?_
  exact rangeEmpty 161

private theorem certified_161_176 : CertifiedRange 161 177 := by
  refine rangeCons 161 177 4173287 prime_4173287 (by decide) (by decide) ?_
  refine rangeCons 162 177 4251553 prime_4251553 (by decide) (by decide) ?_
  refine rangeCons 163 177 4330757 prime_4330757 (by decide) (by decide) ?_
  refine rangeCons 164 177 4410947 prime_4410947 (by decide) (by decide) ?_
  refine rangeCons 165 177 4492157 prime_4492157 (by decide) (by decide) ?_
  refine rangeCons 166 177 4574299 prime_4574299 (by decide) (by decide) ?_
  refine rangeCons 167 177 4657493 prime_4657493 (by decide) (by decide) ?_
  refine rangeCons 168 177 4741643 prime_4741643 (by decide) (by decide) ?_
  refine rangeCons 169 177 4826813 prime_4826813 (by decide) (by decide) ?_
  refine rangeCons 170 177 4913009 prime_4913009 (by decide) (by decide) ?_
  refine rangeCons 171 177 5000213 prime_5000213 (by decide) (by decide) ?_
  refine rangeCons 172 177 5088467 prime_5088467 (by decide) (by decide) ?_
  refine rangeCons 173 177 5177719 prime_5177719 (by decide) (by decide) ?_
  refine rangeCons 174 177 5268031 prime_5268031 (by decide) (by decide) ?_
  refine rangeCons 175 177 5359379 prime_5359379 (by decide) (by decide) ?_
  refine rangeCons 176 177 5451779 prime_5451779 (by decide) (by decide) ?_
  exact rangeEmpty 177

private theorem certified_177_192 : CertifiedRange 177 193 := by
  refine rangeCons 177 193 5545273 prime_5545273 (by decide) (by decide) ?_
  refine rangeCons 178 193 5639759 prime_5639759 (by decide) (by decide) ?_
  refine rangeCons 179 193 5735357 prime_5735357 (by decide) (by decide) ?_
  refine rangeCons 180 193 5832007 prime_5832007 (by decide) (by decide) ?_
  refine rangeCons 181 193 5929747 prime_5929747 (by decide) (by decide) ?_
  refine rangeCons 182 193 6028571 prime_6028571 (by decide) (by decide) ?_
  refine rangeCons 183 193 6128491 prime_6128491 (by decide) (by decide) ?_
  refine rangeCons 184 193 6229507 prime_6229507 (by decide) (by decide) ?_
  refine rangeCons 185 193 6331669 prime_6331669 (by decide) (by decide) ?_
  refine rangeCons 186 193 6434861 prime_6434861 (by decide) (by decide) ?_
  refine rangeCons 187 193 6539209 prime_6539209 (by decide) (by decide) ?_
  refine rangeCons 188 193 6644681 prime_6644681 (by decide) (by decide) ?_
  refine rangeCons 189 193 6751271 prime_6751271 (by decide) (by decide) ?_
  refine rangeCons 190 193 6859003 prime_6859003 (by decide) (by decide) ?_
  refine rangeCons 191 193 6967897 prime_6967897 (by decide) (by decide) ?_
  refine rangeCons 192 193 7077893 prime_7077893 (by decide) (by decide) ?_
  exact rangeEmpty 193

private theorem certified_193_208 : CertifiedRange 193 209 := by
  refine rangeCons 193 209 7189081 prime_7189081 (by decide) (by decide) ?_
  refine rangeCons 194 209 7301389 prime_7301389 (by decide) (by decide) ?_
  refine rangeCons 195 209 7414879 prime_7414879 (by decide) (by decide) ?_
  refine rangeCons 196 209 7529573 prime_7529573 (by decide) (by decide) ?_
  refine rangeCons 197 209 7645387 prime_7645387 (by decide) (by decide) ?_
  refine rangeCons 198 209 7762397 prime_7762397 (by decide) (by decide) ?_
  refine rangeCons 199 209 7880627 prime_7880627 (by decide) (by decide) ?_
  refine rangeCons 200 209 8000009 prime_8000009 (by decide) (by decide) ?_
  refine rangeCons 201 209 8120617 prime_8120617 (by decide) (by decide) ?_
  refine rangeCons 202 209 8242411 prime_8242411 (by decide) (by decide) ?_
  refine rangeCons 203 209 8365447 prime_8365447 (by decide) (by decide) ?_
  refine rangeCons 204 209 8489729 prime_8489729 (by decide) (by decide) ?_
  refine rangeCons 205 209 8615137 prime_8615137 (by decide) (by decide) ?_
  refine rangeCons 206 209 8741839 prime_8741839 (by decide) (by decide) ?_
  refine rangeCons 207 209 8869747 prime_8869747 (by decide) (by decide) ?_
  refine rangeCons 208 209 8998919 prime_8998919 (by decide) (by decide) ?_
  exact rangeEmpty 209

private theorem certified_209_224 : CertifiedRange 209 225 := by
  refine rangeCons 209 225 9129331 prime_9129331 (by decide) (by decide) ?_
  refine rangeCons 210 225 9261013 prime_9261013 (by decide) (by decide) ?_
  refine rangeCons 211 225 9393949 prime_9393949 (by decide) (by decide) ?_
  refine rangeCons 212 225 9528131 prime_9528131 (by decide) (by decide) ?_
  refine rangeCons 213 225 9663629 prime_9663629 (by decide) (by decide) ?_
  refine rangeCons 214 225 9800363 prime_9800363 (by decide) (by decide) ?_
  refine rangeCons 215 225 9938377 prime_9938377 (by decide) (by decide) ?_
  refine rangeCons 216 225 10077721 prime_10077721 (by decide) (by decide) ?_
  refine rangeCons 217 225 10218323 prime_10218323 (by decide) (by decide) ?_
  refine rangeCons 218 225 10360241 prime_10360241 (by decide) (by decide) ?_
  refine rangeCons 219 225 10503461 prime_10503461 (by decide) (by decide) ?_
  refine rangeCons 220 225 10648021 prime_10648021 (by decide) (by decide) ?_
  refine rangeCons 221 225 10793941 prime_10793941 (by decide) (by decide) ?_
  refine rangeCons 222 225 10941059 prime_10941059 (by decide) (by decide) ?_
  refine rangeCons 223 225 11089577 prime_11089577 (by decide) (by decide) ?_
  refine rangeCons 224 225 11239427 prime_11239427 (by decide) (by decide) ?_
  exact rangeEmpty 225

private theorem certified_225_240 : CertifiedRange 225 241 := by
  refine rangeCons 225 241 11390641 prime_11390641 (by decide) (by decide) ?_
  refine rangeCons 226 241 11543227 prime_11543227 (by decide) (by decide) ?_
  refine rangeCons 227 241 11697097 prime_11697097 (by decide) (by decide) ?_
  refine rangeCons 228 241 11852359 prime_11852359 (by decide) (by decide) ?_
  refine rangeCons 229 241 12008999 prime_12008999 (by decide) (by decide) ?_
  refine rangeCons 230 241 12167009 prime_12167009 (by decide) (by decide) ?_
  refine rangeCons 231 241 12326393 prime_12326393 (by decide) (by decide) ?_
  refine rangeCons 232 241 12487177 prime_12487177 (by decide) (by decide) ?_
  refine rangeCons 233 241 12649349 prime_12649349 (by decide) (by decide) ?_
  refine rangeCons 234 241 12812963 prime_12812963 (by decide) (by decide) ?_
  refine rangeCons 235 241 12977879 prime_12977879 (by decide) (by decide) ?_
  refine rangeCons 236 241 13144259 prime_13144259 (by decide) (by decide) ?_
  refine rangeCons 237 241 13312067 prime_13312067 (by decide) (by decide) ?_
  refine rangeCons 238 241 13481287 prime_13481287 (by decide) (by decide) ?_
  refine rangeCons 239 241 13651943 prime_13651943 (by decide) (by decide) ?_
  refine rangeCons 240 241 13824017 prime_13824017 (by decide) (by decide) ?_
  exact rangeEmpty 241

private theorem certified_241_256 : CertifiedRange 241 257 := by
  refine rangeCons 241 257 13997537 prime_13997537 (by decide) (by decide) ?_
  refine rangeCons 242 257 14172493 prime_14172493 (by decide) (by decide) ?_
  refine rangeCons 243 257 14348909 prime_14348909 (by decide) (by decide) ?_
  refine rangeCons 244 257 14526793 prime_14526793 (by decide) (by decide) ?_
  refine rangeCons 245 257 14706127 prime_14706127 (by decide) (by decide) ?_
  refine rangeCons 246 257 14886943 prime_14886943 (by decide) (by decide) ?_
  refine rangeCons 247 257 15069233 prime_15069233 (by decide) (by decide) ?_
  refine rangeCons 248 257 15253009 prime_15253009 (by decide) (by decide) ?_
  refine rangeCons 249 257 15438251 prime_15438251 (by decide) (by decide) ?_
  refine rangeCons 250 257 15625007 prime_15625007 (by decide) (by decide) ?_
  refine rangeCons 251 257 15813257 prime_15813257 (by decide) (by decide) ?_
  refine rangeCons 252 257 16003021 prime_16003021 (by decide) (by decide) ?_
  refine rangeCons 253 257 16194287 prime_16194287 (by decide) (by decide) ?_
  refine rangeCons 254 257 16387081 prime_16387081 (by decide) (by decide) ?_
  refine rangeCons 255 257 16581391 prime_16581391 (by decide) (by decide) ?_
  refine rangeCons 256 257 16777259 prime_16777259 (by decide) (by decide) ?_
  exact rangeEmpty 257

private theorem certified_257_272 : CertifiedRange 257 273 := by
  refine rangeCons 257 273 16974611 prime_16974611 (by decide) (by decide) ?_
  refine rangeCons 258 273 17173523 prime_17173523 (by decide) (by decide) ?_
  refine rangeCons 259 273 17373989 prime_17373989 (by decide) (by decide) ?_
  refine rangeCons 260 273 17576017 prime_17576017 (by decide) (by decide) ?_
  refine rangeCons 261 273 17779613 prime_17779613 (by decide) (by decide) ?_
  refine rangeCons 262 273 17984749 prime_17984749 (by decide) (by decide) ?_
  refine rangeCons 263 273 18191449 prime_18191449 (by decide) (by decide) ?_
  refine rangeCons 264 273 18399749 prime_18399749 (by decide) (by decide) ?_
  refine rangeCons 265 273 18609637 prime_18609637 (by decide) (by decide) ?_
  refine rangeCons 266 273 18821111 prime_18821111 (by decide) (by decide) ?_
  refine rangeCons 267 273 19034173 prime_19034173 (by decide) (by decide) ?_
  refine rangeCons 268 273 19248847 prime_19248847 (by decide) (by decide) ?_
  refine rangeCons 269 273 19465129 prime_19465129 (by decide) (by decide) ?_
  refine rangeCons 270 273 19683007 prime_19683007 (by decide) (by decide) ?_
  refine rangeCons 271 273 19902517 prime_19902517 (by decide) (by decide) ?_
  refine rangeCons 272 273 20123659 prime_20123659 (by decide) (by decide) ?_
  exact rangeEmpty 273

private theorem certified_273_288 : CertifiedRange 273 289 := by
  refine rangeCons 273 289 20346427 prime_20346427 (by decide) (by decide) ?_
  refine rangeCons 274 289 20570839 prime_20570839 (by decide) (by decide) ?_
  refine rangeCons 275 289 20796901 prime_20796901 (by decide) (by decide) ?_
  refine rangeCons 276 289 21024581 prime_21024581 (by decide) (by decide) ?_
  refine rangeCons 277 289 21253937 prime_21253937 (by decide) (by decide) ?_
  refine rangeCons 278 289 21484973 prime_21484973 (by decide) (by decide) ?_
  refine rangeCons 279 289 21717643 prime_21717643 (by decide) (by decide) ?_
  refine rangeCons 280 289 21952003 prime_21952003 (by decide) (by decide) ?_
  refine rangeCons 281 289 22188053 prime_22188053 (by decide) (by decide) ?_
  refine rangeCons 282 289 22425779 prime_22425779 (by decide) (by decide) ?_
  refine rangeCons 283 289 22665191 prime_22665191 (by decide) (by decide) ?_
  refine rangeCons 284 289 22906307 prime_22906307 (by decide) (by decide) ?_
  refine rangeCons 285 289 23149153 prime_23149153 (by decide) (by decide) ?_
  refine rangeCons 286 289 23393659 prime_23393659 (by decide) (by decide) ?_
  refine rangeCons 287 289 23639923 prime_23639923 (by decide) (by decide) ?_
  refine rangeCons 288 289 23887933 prime_23887933 (by decide) (by decide) ?_
  exact rangeEmpty 289

private theorem certified_289_304 : CertifiedRange 289 305 := by
  refine rangeCons 289 305 24137573 prime_24137573 (by decide) (by decide) ?_
  refine rangeCons 290 305 24389003 prime_24389003 (by decide) (by decide) ?_
  refine rangeCons 291 305 24642173 prime_24642173 (by decide) (by decide) ?_
  refine rangeCons 292 305 24897097 prime_24897097 (by decide) (by decide) ?_
  refine rangeCons 293 305 25153763 prime_25153763 (by decide) (by decide) ?_
  refine rangeCons 294 305 25412201 prime_25412201 (by decide) (by decide) ?_
  refine rangeCons 295 305 25672379 prime_25672379 (by decide) (by decide) ?_
  refine rangeCons 296 305 25934341 prime_25934341 (by decide) (by decide) ?_
  refine rangeCons 297 305 26198083 prime_26198083 (by decide) (by decide) ?_
  refine rangeCons 298 305 26463607 prime_26463607 (by decide) (by decide) ?_
  refine rangeCons 299 305 26730901 prime_26730901 (by decide) (by decide) ?_
  refine rangeCons 300 305 27000011 prime_27000011 (by decide) (by decide) ?_
  refine rangeCons 301 305 27270911 prime_27270911 (by decide) (by decide) ?_
  refine rangeCons 302 305 27543611 prime_27543611 (by decide) (by decide) ?_
  refine rangeCons 303 305 27818149 prime_27818149 (by decide) (by decide) ?_
  refine rangeCons 304 305 28094503 prime_28094503 (by decide) (by decide) ?_
  exact rangeEmpty 305

private theorem certified_305_320 : CertifiedRange 305 321 := by
  refine rangeCons 305 321 28372627 prime_28372627 (by decide) (by decide) ?_
  refine rangeCons 306 321 28652623 prime_28652623 (by decide) (by decide) ?_
  refine rangeCons 307 321 28934453 prime_28934453 (by decide) (by decide) ?_
  refine rangeCons 308 321 29218187 prime_29218187 (by decide) (by decide) ?_
  refine rangeCons 309 321 29503657 prime_29503657 (by decide) (by decide) ?_
  refine rangeCons 310 321 29791007 prime_29791007 (by decide) (by decide) ?_
  refine rangeCons 311 321 30080233 prime_30080233 (by decide) (by decide) ?_
  refine rangeCons 312 321 30371377 prime_30371377 (by decide) (by decide) ?_
  refine rangeCons 313 321 30664303 prime_30664303 (by decide) (by decide) ?_
  refine rangeCons 314 321 30959167 prime_30959167 (by decide) (by decide) ?_
  refine rangeCons 315 321 31255897 prime_31255897 (by decide) (by decide) ?_
  refine rangeCons 316 321 31554511 prime_31554511 (by decide) (by decide) ?_
  refine rangeCons 317 321 31855027 prime_31855027 (by decide) (by decide) ?_
  refine rangeCons 318 321 32157451 prime_32157451 (by decide) (by decide) ?_
  refine rangeCons 319 321 32461777 prime_32461777 (by decide) (by decide) ?_
  refine rangeCons 320 321 32768011 prime_32768011 (by decide) (by decide) ?_
  exact rangeEmpty 321

private theorem certified_321_336 : CertifiedRange 321 337 := by
  refine rangeCons 321 337 33076171 prime_33076171 (by decide) (by decide) ?_
  refine rangeCons 322 337 33386273 prime_33386273 (by decide) (by decide) ?_
  refine rangeCons 323 337 33698279 prime_33698279 (by decide) (by decide) ?_
  refine rangeCons 324 337 34012229 prime_34012229 (by decide) (by decide) ?_
  refine rangeCons 325 337 34328131 prime_34328131 (by decide) (by decide) ?_
  refine rangeCons 326 337 34645991 prime_34645991 (by decide) (by decide) ?_
  refine rangeCons 327 337 34965817 prime_34965817 (by decide) (by decide) ?_
  refine rangeCons 328 337 35287561 prime_35287561 (by decide) (by decide) ?_
  refine rangeCons 329 337 35611307 prime_35611307 (by decide) (by decide) ?_
  refine rangeCons 330 337 35937047 prime_35937047 (by decide) (by decide) ?_
  refine rangeCons 331 337 36264707 prime_36264707 (by decide) (by decide) ?_
  refine rangeCons 332 337 36594373 prime_36594373 (by decide) (by decide) ?_
  refine rangeCons 333 337 36926047 prime_36926047 (by decide) (by decide) ?_
  refine rangeCons 334 337 37259713 prime_37259713 (by decide) (by decide) ?_
  refine rangeCons 335 337 37595387 prime_37595387 (by decide) (by decide) ?_
  refine rangeCons 336 337 37933067 prime_37933067 (by decide) (by decide) ?_
  exact rangeEmpty 337

private theorem certified_337_352 : CertifiedRange 337 353 := by
  refine rangeCons 337 353 38272757 prime_38272757 (by decide) (by decide) ?_
  refine rangeCons 338 353 38614483 prime_38614483 (by decide) (by decide) ?_
  refine rangeCons 339 353 38958229 prime_38958229 (by decide) (by decide) ?_
  refine rangeCons 340 353 39304037 prime_39304037 (by decide) (by decide) ?_
  refine rangeCons 341 353 39651823 prime_39651823 (by decide) (by decide) ?_
  refine rangeCons 342 353 40001711 prime_40001711 (by decide) (by decide) ?_
  refine rangeCons 343 353 40353611 prime_40353611 (by decide) (by decide) ?_
  refine rangeCons 344 353 40707613 prime_40707613 (by decide) (by decide) ?_
  refine rangeCons 345 353 41063629 prime_41063629 (by decide) (by decide) ?_
  refine rangeCons 346 353 41421761 prime_41421761 (by decide) (by decide) ?_
  refine rangeCons 347 353 41781941 prime_41781941 (by decide) (by decide) ?_
  refine rangeCons 348 353 42144217 prime_42144217 (by decide) (by decide) ?_
  refine rangeCons 349 353 42508559 prime_42508559 (by decide) (by decide) ?_
  refine rangeCons 350 353 42875033 prime_42875033 (by decide) (by decide) ?_
  refine rangeCons 351 353 43243583 prime_43243583 (by decide) (by decide) ?_
  refine rangeCons 352 353 43614227 prime_43614227 (by decide) (by decide) ?_
  exact rangeEmpty 353

private theorem certified_353_368 : CertifiedRange 353 369 := by
  refine rangeCons 353 369 43986991 prime_43986991 (by decide) (by decide) ?_
  refine rangeCons 354 369 44361913 prime_44361913 (by decide) (by decide) ?_
  refine rangeCons 355 369 44738879 prime_44738879 (by decide) (by decide) ?_
  refine rangeCons 356 369 45118033 prime_45118033 (by decide) (by decide) ?_
  refine rangeCons 357 369 45499297 prime_45499297 (by decide) (by decide) ?_
  refine rangeCons 358 369 45882737 prime_45882737 (by decide) (by decide) ?_
  refine rangeCons 359 369 46268293 prime_46268293 (by decide) (by decide) ?_
  refine rangeCons 360 369 46656011 prime_46656011 (by decide) (by decide) ?_
  refine rangeCons 361 369 47045897 prime_47045897 (by decide) (by decide) ?_
  refine rangeCons 362 369 47437961 prime_47437961 (by decide) (by decide) ?_
  refine rangeCons 363 369 47832149 prime_47832149 (by decide) (by decide) ?_
  refine rangeCons 364 369 48228553 prime_48228553 (by decide) (by decide) ?_
  refine rangeCons 365 369 48627143 prime_48627143 (by decide) (by decide) ?_
  refine rangeCons 366 369 49027919 prime_49027919 (by decide) (by decide) ?_
  refine rangeCons 367 369 49430879 prime_49430879 (by decide) (by decide) ?_
  refine rangeCons 368 369 49836043 prime_49836043 (by decide) (by decide) ?_
  exact rangeEmpty 369

private theorem certified_369_384 : CertifiedRange 369 385 := by
  refine rangeCons 369 385 50243411 prime_50243411 (by decide) (by decide) ?_
  refine rangeCons 370 385 50653003 prime_50653003 (by decide) (by decide) ?_
  refine rangeCons 371 385 51064831 prime_51064831 (by decide) (by decide) ?_
  refine rangeCons 372 385 51478859 prime_51478859 (by decide) (by decide) ?_
  refine rangeCons 373 385 51895141 prime_51895141 (by decide) (by decide) ?_
  refine rangeCons 374 385 52313627 prime_52313627 (by decide) (by decide) ?_
  refine rangeCons 375 385 52734389 prime_52734389 (by decide) (by decide) ?_
  refine rangeCons 376 385 53157427 prime_53157427 (by decide) (by decide) ?_
  refine rangeCons 377 385 53582651 prime_53582651 (by decide) (by decide) ?_
  refine rangeCons 378 385 54010163 prime_54010163 (by decide) (by decide) ?_
  refine rangeCons 379 385 54439943 prime_54439943 (by decide) (by decide) ?_
  refine rangeCons 380 385 54872011 prime_54872011 (by decide) (by decide) ?_
  refine rangeCons 381 385 55306369 prime_55306369 (by decide) (by decide) ?_
  refine rangeCons 382 385 55742993 prime_55742993 (by decide) (by decide) ?_
  refine rangeCons 383 385 56181899 prime_56181899 (by decide) (by decide) ?_
  refine rangeCons 384 385 56623153 prime_56623153 (by decide) (by decide) ?_
  exact rangeEmpty 385

private theorem certified_385_400 : CertifiedRange 385 401 := by
  refine rangeCons 385 401 57066643 prime_57066643 (by decide) (by decide) ?_
  refine rangeCons 386 401 57512461 prime_57512461 (by decide) (by decide) ?_
  refine rangeCons 387 401 57960619 prime_57960619 (by decide) (by decide) ?_
  refine rangeCons 388 401 58411097 prime_58411097 (by decide) (by decide) ?_
  refine rangeCons 389 401 58863901 prime_58863901 (by decide) (by decide) ?_
  refine rangeCons 390 401 59319019 prime_59319019 (by decide) (by decide) ?_
  refine rangeCons 391 401 59776477 prime_59776477 (by decide) (by decide) ?_
  refine rangeCons 392 401 60236303 prime_60236303 (by decide) (by decide) ?_
  refine rangeCons 393 401 60698471 prime_60698471 (by decide) (by decide) ?_
  refine rangeCons 394 401 61162987 prime_61162987 (by decide) (by decide) ?_
  refine rangeCons 395 401 61629877 prime_61629877 (by decide) (by decide) ?_
  refine rangeCons 396 401 62099161 prime_62099161 (by decide) (by decide) ?_
  refine rangeCons 397 401 62570789 prime_62570789 (by decide) (by decide) ?_
  refine rangeCons 398 401 63044803 prime_63044803 (by decide) (by decide) ?_
  refine rangeCons 399 401 63521219 prime_63521219 (by decide) (by decide) ?_
  refine rangeCons 400 401 64000031 prime_64000031 (by decide) (by decide) ?_
  exact rangeEmpty 401

private theorem certified_401_416 : CertifiedRange 401 417 := by
  refine rangeCons 401 417 64481251 prime_64481251 (by decide) (by decide) ?_
  refine rangeCons 402 417 64964831 prime_64964831 (by decide) (by decide) ?_
  refine rangeCons 403 417 65450849 prime_65450849 (by decide) (by decide) ?_
  refine rangeCons 404 417 65939273 prime_65939273 (by decide) (by decide) ?_
  refine rangeCons 405 417 66430163 prime_66430163 (by decide) (by decide) ?_
  refine rangeCons 406 417 66923447 prime_66923447 (by decide) (by decide) ?_
  refine rangeCons 407 417 67419167 prime_67419167 (by decide) (by decide) ?_
  refine rangeCons 408 417 67917331 prime_67917331 (by decide) (by decide) ?_
  refine rangeCons 409 417 68417941 prime_68417941 (by decide) (by decide) ?_
  refine rangeCons 410 417 68921003 prime_68921003 (by decide) (by decide) ?_
  refine rangeCons 411 417 69426547 prime_69426547 (by decide) (by decide) ?_
  refine rangeCons 412 417 69934537 prime_69934537 (by decide) (by decide) ?_
  refine rangeCons 413 417 70445017 prime_70445017 (by decide) (by decide) ?_
  refine rangeCons 414 417 70957961 prime_70957961 (by decide) (by decide) ?_
  refine rangeCons 415 417 71473399 prime_71473399 (by decide) (by decide) ?_
  refine rangeCons 416 417 71991329 prime_71991329 (by decide) (by decide) ?_
  exact rangeEmpty 417

private theorem certified_417_432 : CertifiedRange 417 433 := by
  refine rangeCons 417 433 72511723 prime_72511723 (by decide) (by decide) ?_
  refine rangeCons 418 433 73034657 prime_73034657 (by decide) (by decide) ?_
  refine rangeCons 419 433 73560061 prime_73560061 (by decide) (by decide) ?_
  refine rangeCons 420 433 74088013 prime_74088013 (by decide) (by decide) ?_
  refine rangeCons 421 433 74618473 prime_74618473 (by decide) (by decide) ?_
  refine rangeCons 422 433 75151457 prime_75151457 (by decide) (by decide) ?_
  refine rangeCons 423 433 75686983 prime_75686983 (by decide) (by decide) ?_
  refine rangeCons 424 433 76225031 prime_76225031 (by decide) (by decide) ?_
  refine rangeCons 425 433 76765627 prime_76765627 (by decide) (by decide) ?_
  refine rangeCons 426 433 77308783 prime_77308783 (by decide) (by decide) ?_
  refine rangeCons 427 433 77854493 prime_77854493 (by decide) (by decide) ?_
  refine rangeCons 428 433 78402761 prime_78402761 (by decide) (by decide) ?_
  refine rangeCons 429 433 78953599 prime_78953599 (by decide) (by decide) ?_
  refine rangeCons 430 433 79507003 prime_79507003 (by decide) (by decide) ?_
  refine rangeCons 431 433 80062993 prime_80062993 (by decide) (by decide) ?_
  refine rangeCons 432 433 80621609 prime_80621609 (by decide) (by decide) ?_
  exact rangeEmpty 433

private theorem certified_433_448 : CertifiedRange 433 449 := by
  refine rangeCons 433 449 81182767 prime_81182767 (by decide) (by decide) ?_
  refine rangeCons 434 449 81746507 prime_81746507 (by decide) (by decide) ?_
  refine rangeCons 435 449 82312877 prime_82312877 (by decide) (by decide) ?_
  refine rangeCons 436 449 82881889 prime_82881889 (by decide) (by decide) ?_
  refine rangeCons 437 449 83453479 prime_83453479 (by decide) (by decide) ?_
  refine rangeCons 438 449 84027677 prime_84027677 (by decide) (by decide) ?_
  refine rangeCons 439 449 84604537 prime_84604537 (by decide) (by decide) ?_
  refine rangeCons 440 449 85184017 prime_85184017 (by decide) (by decide) ?_
  refine rangeCons 441 449 85766147 prime_85766147 (by decide) (by decide) ?_
  refine rangeCons 442 449 86350921 prime_86350921 (by decide) (by decide) ?_
  refine rangeCons 443 449 86938333 prime_86938333 (by decide) (by decide) ?_
  refine rangeCons 444 449 87528391 prime_87528391 (by decide) (by decide) ?_
  refine rangeCons 445 449 88121141 prime_88121141 (by decide) (by decide) ?_
  refine rangeCons 446 449 88716569 prime_88716569 (by decide) (by decide) ?_
  refine rangeCons 447 449 89314637 prime_89314637 (by decide) (by decide) ?_
  refine rangeCons 448 449 89915437 prime_89915437 (by decide) (by decide) ?_
  exact rangeEmpty 449

private theorem certified_449_464 : CertifiedRange 449 465 := by
  refine rangeCons 449 465 90518861 prime_90518861 (by decide) (by decide) ?_
  refine rangeCons 450 465 91125017 prime_91125017 (by decide) (by decide) ?_
  refine rangeCons 451 465 91733861 prime_91733861 (by decide) (by decide) ?_
  refine rangeCons 452 465 92345417 prime_92345417 (by decide) (by decide) ?_
  refine rangeCons 453 465 92959687 prime_92959687 (by decide) (by decide) ?_
  refine rangeCons 454 465 93576667 prime_93576667 (by decide) (by decide) ?_
  refine rangeCons 455 465 94196407 prime_94196407 (by decide) (by decide) ?_
  refine rangeCons 456 465 94818833 prime_94818833 (by decide) (by decide) ?_
  refine rangeCons 457 465 95444003 prime_95444003 (by decide) (by decide) ?_
  refine rangeCons 458 465 96071929 prime_96071929 (by decide) (by decide) ?_
  refine rangeCons 459 465 96702601 prime_96702601 (by decide) (by decide) ?_
  refine rangeCons 460 465 97336021 prime_97336021 (by decide) (by decide) ?_
  refine rangeCons 461 465 97972187 prime_97972187 (by decide) (by decide) ?_
  refine rangeCons 462 465 98611147 prime_98611147 (by decide) (by decide) ?_
  refine rangeCons 463 465 99252859 prime_99252859 (by decide) (by decide) ?_
  refine rangeCons 464 465 99897353 prime_99897353 (by decide) (by decide) ?_
  exact rangeEmpty 465

private theorem certified_465_480 : CertifiedRange 465 481 := by
  refine rangeCons 465 481 100544683 prime_100544683 (by decide) (by decide) ?_
  refine rangeCons 466 481 101194699 prime_101194699 (by decide) (by decide) ?_
  refine rangeCons 467 481 101847601 prime_101847601 (by decide) (by decide) ?_
  refine rangeCons 468 481 102503243 prime_102503243 (by decide) (by decide) ?_
  refine rangeCons 469 481 103161713 prime_103161713 (by decide) (by decide) ?_
  refine rangeCons 470 481 103823003 prime_103823003 (by decide) (by decide) ?_
  refine rangeCons 471 481 104487179 prime_104487179 (by decide) (by decide) ?_
  refine rangeCons 472 481 105154051 prime_105154051 (by decide) (by decide) ?_
  refine rangeCons 473 481 105823819 prime_105823819 (by decide) (by decide) ?_
  refine rangeCons 474 481 106496459 prime_106496459 (by decide) (by decide) ?_
  refine rangeCons 475 481 107171887 prime_107171887 (by decide) (by decide) ?_
  refine rangeCons 476 481 107850187 prime_107850187 (by decide) (by decide) ?_
  refine rangeCons 477 481 108531343 prime_108531343 (by decide) (by decide) ?_
  refine rangeCons 478 481 109215383 prime_109215383 (by decide) (by decide) ?_
  refine rangeCons 479 481 109902253 prime_109902253 (by decide) (by decide) ?_
  refine rangeCons 480 481 110592029 prime_110592029 (by decide) (by decide) ?_
  exact rangeEmpty 481

private theorem certified_481_496 : CertifiedRange 481 497 := by
  refine rangeCons 481 497 111284681 prime_111284681 (by decide) (by decide) ?_
  refine rangeCons 482 497 111980177 prime_111980177 (by decide) (by decide) ?_
  refine rangeCons 483 497 112678589 prime_112678589 (by decide) (by decide) ?_
  refine rangeCons 484 497 113379941 prime_113379941 (by decide) (by decide) ?_
  refine rangeCons 485 497 114084193 prime_114084193 (by decide) (by decide) ?_
  refine rangeCons 486 497 114791263 prime_114791263 (by decide) (by decide) ?_
  refine rangeCons 487 497 115501307 prime_115501307 (by decide) (by decide) ?_
  refine rangeCons 488 497 116214277 prime_116214277 (by decide) (by decide) ?_
  refine rangeCons 489 497 116930221 prime_116930221 (by decide) (by decide) ?_
  refine rangeCons 490 497 117649031 prime_117649031 (by decide) (by decide) ?_
  refine rangeCons 491 497 118370773 prime_118370773 (by decide) (by decide) ?_
  refine rangeCons 492 497 119095499 prime_119095499 (by decide) (by decide) ?_
  refine rangeCons 493 497 119823167 prime_119823167 (by decide) (by decide) ?_
  refine rangeCons 494 497 120553789 prime_120553789 (by decide) (by decide) ?_
  refine rangeCons 495 497 121287377 prime_121287377 (by decide) (by decide) ?_
  refine rangeCons 496 497 122023939 prime_122023939 (by decide) (by decide) ?_
  exact rangeEmpty 497

private theorem certified_497_512 : CertifiedRange 497 513 := by
  refine rangeCons 497 513 122763479 prime_122763479 (by decide) (by decide) ?_
  refine rangeCons 498 513 123505997 prime_123505997 (by decide) (by decide) ?_
  refine rangeCons 499 513 124251509 prime_124251509 (by decide) (by decide) ?_
  refine rangeCons 500 513 125000003 prime_125000003 (by decide) (by decide) ?_
  refine rangeCons 501 513 125751503 prime_125751503 (by decide) (by decide) ?_
  refine rangeCons 502 513 126506011 prime_126506011 (by decide) (by decide) ?_
  refine rangeCons 503 513 127263529 prime_127263529 (by decide) (by decide) ?_
  refine rangeCons 504 513 128024081 prime_128024081 (by decide) (by decide) ?_
  refine rangeCons 505 513 128787641 prime_128787641 (by decide) (by decide) ?_
  refine rangeCons 506 513 129554237 prime_129554237 (by decide) (by decide) ?_
  refine rangeCons 507 513 130323847 prime_130323847 (by decide) (by decide) ?_
  refine rangeCons 508 513 131096531 prime_131096531 (by decide) (by decide) ?_
  refine rangeCons 509 513 131872231 prime_131872231 (by decide) (by decide) ?_
  refine rangeCons 510 513 132651011 prime_132651011 (by decide) (by decide) ?_
  refine rangeCons 511 513 133432837 prime_133432837 (by decide) (by decide) ?_
  refine rangeCons 512 513 134217757 prime_134217757 (by decide) (by decide) ?_
  exact rangeEmpty 513

private theorem certified_513_528 : CertifiedRange 513 529 := by
  refine rangeCons 513 529 135005723 prime_135005723 (by decide) (by decide) ?_
  refine rangeCons 514 529 135796751 prime_135796751 (by decide) (by decide) ?_
  refine rangeCons 515 529 136590877 prime_136590877 (by decide) (by decide) ?_
  refine rangeCons 516 529 137388103 prime_137388103 (by decide) (by decide) ?_
  refine rangeCons 517 529 138188429 prime_138188429 (by decide) (by decide) ?_
  refine rangeCons 518 529 138991837 prime_138991837 (by decide) (by decide) ?_
  refine rangeCons 519 529 139798363 prime_139798363 (by decide) (by decide) ?_
  refine rangeCons 520 529 140608021 prime_140608021 (by decide) (by decide) ?_
  refine rangeCons 521 529 141420779 prime_141420779 (by decide) (by decide) ?_
  refine rangeCons 522 529 142236697 prime_142236697 (by decide) (by decide) ?_
  refine rangeCons 523 529 143055673 prime_143055673 (by decide) (by decide) ?_
  refine rangeCons 524 529 143877829 prime_143877829 (by decide) (by decide) ?_
  refine rangeCons 525 529 144703129 prime_144703129 (by decide) (by decide) ?_
  refine rangeCons 526 529 145531597 prime_145531597 (by decide) (by decide) ?_
  refine rangeCons 527 529 146363197 prime_146363197 (by decide) (by decide) ?_
  refine rangeCons 528 529 147197977 prime_147197977 (by decide) (by decide) ?_
  exact rangeEmpty 529

private theorem certified_529_544 : CertifiedRange 529 545 := by
  refine rangeCons 529 545 148035893 prime_148035893 (by decide) (by decide) ?_
  refine rangeCons 530 545 148877009 prime_148877009 (by decide) (by decide) ?_
  refine rangeCons 531 545 149721301 prime_149721301 (by decide) (by decide) ?_
  refine rangeCons 532 545 150568807 prime_150568807 (by decide) (by decide) ?_
  refine rangeCons 533 545 151419439 prime_151419439 (by decide) (by decide) ?_
  refine rangeCons 534 545 152273351 prime_152273351 (by decide) (by decide) ?_
  refine rangeCons 535 545 153130379 prime_153130379 (by decide) (by decide) ?_
  refine rangeCons 536 545 153990689 prime_153990689 (by decide) (by decide) ?_
  refine rangeCons 537 545 154854157 prime_154854157 (by decide) (by decide) ?_
  refine rangeCons 538 545 155720881 prime_155720881 (by decide) (by decide) ?_
  refine rangeCons 539 545 156590851 prime_156590851 (by decide) (by decide) ?_
  refine rangeCons 540 545 157464017 prime_157464017 (by decide) (by decide) ?_
  refine rangeCons 541 545 158340439 prime_158340439 (by decide) (by decide) ?_
  refine rangeCons 542 545 159220091 prime_159220091 (by decide) (by decide) ?_
  refine rangeCons 543 545 160103017 prime_160103017 (by decide) (by decide) ?_
  refine rangeCons 544 545 160989193 prime_160989193 (by decide) (by decide) ?_
  exact rangeEmpty 545

private theorem certified_545_560 : CertifiedRange 545 561 := by
  refine rangeCons 545 561 161878637 prime_161878637 (by decide) (by decide) ?_
  refine rangeCons 546 561 162771361 prime_162771361 (by decide) (by decide) ?_
  refine rangeCons 547 561 163667353 prime_163667353 (by decide) (by decide) ?_
  refine rangeCons 548 561 164566603 prime_164566603 (by decide) (by decide) ?_
  refine rangeCons 549 561 165469151 prime_165469151 (by decide) (by decide) ?_
  refine rangeCons 550 561 166375021 prime_166375021 (by decide) (by decide) ?_
  refine rangeCons 551 561 167284177 prime_167284177 (by decide) (by decide) ?_
  refine rangeCons 552 561 168196649 prime_168196649 (by decide) (by decide) ?_
  refine rangeCons 553 561 169112429 prime_169112429 (by decide) (by decide) ?_
  refine rangeCons 554 561 170031481 prime_170031481 (by decide) (by decide) ?_
  refine rangeCons 555 561 170953877 prime_170953877 (by decide) (by decide) ?_
  refine rangeCons 556 561 171879671 prime_171879671 (by decide) (by decide) ?_
  refine rangeCons 557 561 172808737 prime_172808737 (by decide) (by decide) ?_
  refine rangeCons 558 561 173741119 prime_173741119 (by decide) (by decide) ?_
  refine rangeCons 559 561 174676883 prime_174676883 (by decide) (by decide) ?_
  refine rangeCons 560 561 175616009 prime_175616009 (by decide) (by decide) ?_
  exact rangeEmpty 561

private theorem certified_561_576 : CertifiedRange 561 577 := by
  refine rangeCons 561 577 176558483 prime_176558483 (by decide) (by decide) ?_
  refine rangeCons 562 577 177504407 prime_177504407 (by decide) (by decide) ?_
  refine rangeCons 563 577 178453591 prime_178453591 (by decide) (by decide) ?_
  refine rangeCons 564 577 179406167 prime_179406167 (by decide) (by decide) ?_
  refine rangeCons 565 577 180362137 prime_180362137 (by decide) (by decide) ?_
  refine rangeCons 566 577 181321501 prime_181321501 (by decide) (by decide) ?_
  refine rangeCons 567 577 182284279 prime_182284279 (by decide) (by decide) ?_
  refine rangeCons 568 577 183250439 prime_183250439 (by decide) (by decide) ?_
  refine rangeCons 569 577 184220027 prime_184220027 (by decide) (by decide) ?_
  refine rangeCons 570 577 185193013 prime_185193013 (by decide) (by decide) ?_
  refine rangeCons 571 577 186169447 prime_186169447 (by decide) (by decide) ?_
  refine rangeCons 572 577 187149257 prime_187149257 (by decide) (by decide) ?_
  refine rangeCons 573 577 188132537 prime_188132537 (by decide) (by decide) ?_
  refine rangeCons 574 577 189119239 prime_189119239 (by decide) (by decide) ?_
  refine rangeCons 575 577 190109377 prime_190109377 (by decide) (by decide) ?_
  refine rangeCons 576 577 191102981 prime_191102981 (by decide) (by decide) ?_
  exact rangeEmpty 577

private theorem certified_577_592 : CertifiedRange 577 593 := by
  refine rangeCons 577 593 192100057 prime_192100057 (by decide) (by decide) ?_
  refine rangeCons 578 593 193100627 prime_193100627 (by decide) (by decide) ?_
  refine rangeCons 579 593 194104541 prime_194104541 (by decide) (by decide) ?_
  refine rangeCons 580 593 195112061 prime_195112061 (by decide) (by decide) ?_
  refine rangeCons 581 593 196122947 prime_196122947 (by decide) (by decide) ?_
  refine rangeCons 582 593 197137373 prime_197137373 (by decide) (by decide) ?_
  refine rangeCons 583 593 198155311 prime_198155311 (by decide) (by decide) ?_
  refine rangeCons 584 593 199176707 prime_199176707 (by decide) (by decide) ?_
  refine rangeCons 585 593 200201669 prime_200201669 (by decide) (by decide) ?_
  refine rangeCons 586 593 201230063 prime_201230063 (by decide) (by decide) ?_
  refine rangeCons 587 593 202262029 prime_202262029 (by decide) (by decide) ?_
  refine rangeCons 588 593 203297477 prime_203297477 (by decide) (by decide) ?_
  refine rangeCons 589 593 204336493 prime_204336493 (by decide) (by decide) ?_
  refine rangeCons 590 593 205379011 prime_205379011 (by decide) (by decide) ?_
  refine rangeCons 591 593 206425097 prime_206425097 (by decide) (by decide) ?_
  refine rangeCons 592 593 207474733 prime_207474733 (by decide) (by decide) ?_
  exact rangeEmpty 593

private theorem certified_593_608 : CertifiedRange 593 609 := by
  refine rangeCons 593 609 208527863 prime_208527863 (by decide) (by decide) ?_
  refine rangeCons 594 609 209584589 prime_209584589 (by decide) (by decide) ?_
  refine rangeCons 595 609 210644881 prime_210644881 (by decide) (by decide) ?_
  refine rangeCons 596 609 211708741 prime_211708741 (by decide) (by decide) ?_
  refine rangeCons 597 609 212776189 prime_212776189 (by decide) (by decide) ?_
  refine rangeCons 598 609 213847217 prime_213847217 (by decide) (by decide) ?_
  refine rangeCons 599 609 214921823 prime_214921823 (by decide) (by decide) ?_
  refine rangeCons 600 609 216000007 prime_216000007 (by decide) (by decide) ?_
  refine rangeCons 601 609 217081811 prime_217081811 (by decide) (by decide) ?_
  refine rangeCons 602 609 218167211 prime_218167211 (by decide) (by decide) ?_
  refine rangeCons 603 609 219256243 prime_219256243 (by decide) (by decide) ?_
  refine rangeCons 604 609 220348867 prime_220348867 (by decide) (by decide) ?_
  refine rangeCons 605 609 221445181 prime_221445181 (by decide) (by decide) ?_
  refine rangeCons 606 609 222545051 prime_222545051 (by decide) (by decide) ?_
  refine rangeCons 607 609 223648559 prime_223648559 (by decide) (by decide) ?_
  refine rangeCons 608 609 224755763 prime_224755763 (by decide) (by decide) ?_
  exact rangeEmpty 609

private theorem certified_609_624 : CertifiedRange 609 625 := by
  refine rangeCons 609 625 225866561 prime_225866561 (by decide) (by decide) ?_
  refine rangeCons 610 625 226981003 prime_226981003 (by decide) (by decide) ?_
  refine rangeCons 611 625 228099197 prime_228099197 (by decide) (by decide) ?_
  refine rangeCons 612 625 229220941 prime_229220941 (by decide) (by decide) ?_
  refine rangeCons 613 625 230346407 prime_230346407 (by decide) (by decide) ?_
  refine rangeCons 614 625 231475547 prime_231475547 (by decide) (by decide) ?_
  refine rangeCons 615 625 232608421 prime_232608421 (by decide) (by decide) ?_
  refine rangeCons 616 625 233744899 prime_233744899 (by decide) (by decide) ?_
  refine rangeCons 617 625 234885149 prime_234885149 (by decide) (by decide) ?_
  refine rangeCons 618 625 236029051 prime_236029051 (by decide) (by decide) ?_
  refine rangeCons 619 625 237176671 prime_237176671 (by decide) (by decide) ?_
  refine rangeCons 620 625 238328017 prime_238328017 (by decide) (by decide) ?_
  refine rangeCons 621 625 239483077 prime_239483077 (by decide) (by decide) ?_
  refine rangeCons 622 625 240641861 prime_240641861 (by decide) (by decide) ?_
  refine rangeCons 623 625 241804399 prime_241804399 (by decide) (by decide) ?_
  refine rangeCons 624 625 242970649 prime_242970649 (by decide) (by decide) ?_
  exact rangeEmpty 625

private theorem certified_625_640 : CertifiedRange 625 641 := by
  refine rangeCons 625 641 244140683 prime_244140683 (by decide) (by decide) ?_
  refine rangeCons 626 641 245314397 prime_245314397 (by decide) (by decide) ?_
  refine rangeCons 627 641 246491899 prime_246491899 (by decide) (by decide) ?_
  refine rangeCons 628 641 247673183 prime_247673183 (by decide) (by decide) ?_
  refine rangeCons 629 641 248858201 prime_248858201 (by decide) (by decide) ?_
  refine rangeCons 630 641 250047029 prime_250047029 (by decide) (by decide) ?_
  refine rangeCons 631 641 251239601 prime_251239601 (by decide) (by decide) ?_
  refine rangeCons 632 641 252435973 prime_252435973 (by decide) (by decide) ?_
  refine rangeCons 633 641 253636153 prime_253636153 (by decide) (by decide) ?_
  refine rangeCons 634 641 254840107 prime_254840107 (by decide) (by decide) ?_
  refine rangeCons 635 641 256047899 prime_256047899 (by decide) (by decide) ?_
  refine rangeCons 636 641 257259473 prime_257259473 (by decide) (by decide) ?_
  refine rangeCons 637 641 258474877 prime_258474877 (by decide) (by decide) ?_
  refine rangeCons 638 641 259694087 prime_259694087 (by decide) (by decide) ?_
  refine rangeCons 639 641 260917121 prime_260917121 (by decide) (by decide) ?_
  refine rangeCons 640 641 262144009 prime_262144009 (by decide) (by decide) ?_
  exact rangeEmpty 641

private theorem certified_641_656 : CertifiedRange 641 657 := by
  refine rangeCons 641 657 263374739 prime_263374739 (by decide) (by decide) ?_
  refine rangeCons 642 657 264609341 prime_264609341 (by decide) (by decide) ?_
  refine rangeCons 643 657 265847749 prime_265847749 (by decide) (by decide) ?_
  refine rangeCons 644 657 267089987 prime_267089987 (by decide) (by decide) ?_
  refine rangeCons 645 657 268336129 prime_268336129 (by decide) (by decide) ?_
  refine rangeCons 646 657 269586173 prime_269586173 (by decide) (by decide) ?_
  refine rangeCons 647 657 270840029 prime_270840029 (by decide) (by decide) ?_
  refine rangeCons 648 657 272097811 prime_272097811 (by decide) (by decide) ?_
  refine rangeCons 649 657 273359459 prime_273359459 (by decide) (by decide) ?_
  refine rangeCons 650 657 274625077 prime_274625077 (by decide) (by decide) ?_
  refine rangeCons 651 657 275894473 prime_275894473 (by decide) (by decide) ?_
  refine rangeCons 652 657 277167817 prime_277167817 (by decide) (by decide) ?_
  refine rangeCons 653 657 278445121 prime_278445121 (by decide) (by decide) ?_
  refine rangeCons 654 657 279726301 prime_279726301 (by decide) (by decide) ?_
  refine rangeCons 655 657 281011399 prime_281011399 (by decide) (by decide) ?_
  refine rangeCons 656 657 282300439 prime_282300439 (by decide) (by decide) ?_
  exact rangeEmpty 657

private theorem certified_657_672 : CertifiedRange 657 673 := by
  refine rangeCons 657 673 283593397 prime_283593397 (by decide) (by decide) ?_
  refine rangeCons 658 673 284890321 prime_284890321 (by decide) (by decide) ?_
  refine rangeCons 659 673 286191203 prime_286191203 (by decide) (by decide) ?_
  refine rangeCons 660 673 287496043 prime_287496043 (by decide) (by decide) ?_
  refine rangeCons 661 673 288804799 prime_288804799 (by decide) (by decide) ?_
  refine rangeCons 662 673 290117557 prime_290117557 (by decide) (by decide) ?_
  refine rangeCons 663 673 291434251 prime_291434251 (by decide) (by decide) ?_
  refine rangeCons 664 673 292754953 prime_292754953 (by decide) (by decide) ?_
  refine rangeCons 665 673 294079627 prime_294079627 (by decide) (by decide) ?_
  refine rangeCons 666 673 295408307 prime_295408307 (by decide) (by decide) ?_
  refine rangeCons 667 673 296740987 prime_296740987 (by decide) (by decide) ?_
  refine rangeCons 668 673 298077641 prime_298077641 (by decide) (by decide) ?_
  refine rangeCons 669 673 299418337 prime_299418337 (by decide) (by decide) ?_
  refine rangeCons 670 673 300763007 prime_300763007 (by decide) (by decide) ?_
  refine rangeCons 671 673 302111717 prime_302111717 (by decide) (by decide) ?_
  refine rangeCons 672 673 303464489 prime_303464489 (by decide) (by decide) ?_
  exact rangeEmpty 673

private theorem certified_673_688 : CertifiedRange 673 689 := by
  refine rangeCons 673 689 304821227 prime_304821227 (by decide) (by decide) ?_
  refine rangeCons 674 689 306182039 prime_306182039 (by decide) (by decide) ?_
  refine rangeCons 675 689 307546891 prime_307546891 (by decide) (by decide) ?_
  refine rangeCons 676 689 308915797 prime_308915797 (by decide) (by decide) ?_
  refine rangeCons 677 689 310288757 prime_310288757 (by decide) (by decide) ?_
  refine rangeCons 678 689 311665769 prime_311665769 (by decide) (by decide) ?_
  refine rangeCons 679 689 313046843 prime_313046843 (by decide) (by decide) ?_
  refine rangeCons 680 689 314432009 prime_314432009 (by decide) (by decide) ?_
  refine rangeCons 681 689 315821251 prime_315821251 (by decide) (by decide) ?_
  refine rangeCons 682 689 317214571 prime_317214571 (by decide) (by decide) ?_
  refine rangeCons 683 689 318611989 prime_318611989 (by decide) (by decide) ?_
  refine rangeCons 684 689 320013509 prime_320013509 (by decide) (by decide) ?_
  refine rangeCons 685 689 321419149 prime_321419149 (by decide) (by decide) ?_
  refine rangeCons 686 689 322828859 prime_322828859 (by decide) (by decide) ?_
  refine rangeCons 687 689 324242749 prime_324242749 (by decide) (by decide) ?_
  refine rangeCons 688 689 325660693 prime_325660693 (by decide) (by decide) ?_
  exact rangeEmpty 689

private theorem certified_689_704 : CertifiedRange 689 705 := by
  refine rangeCons 689 705 327082781 prime_327082781 (by decide) (by decide) ?_
  refine rangeCons 690 705 328509019 prime_328509019 (by decide) (by decide) ?_
  refine rangeCons 691 705 329939381 prime_329939381 (by decide) (by decide) ?_
  refine rangeCons 692 705 331373891 prime_331373891 (by decide) (by decide) ?_
  refine rangeCons 693 705 332812567 prime_332812567 (by decide) (by decide) ?_
  refine rangeCons 694 705 334255387 prime_334255387 (by decide) (by decide) ?_
  refine rangeCons 695 705 335702387 prime_335702387 (by decide) (by decide) ?_
  refine rangeCons 696 705 337153541 prime_337153541 (by decide) (by decide) ?_
  refine rangeCons 697 705 338608889 prime_338608889 (by decide) (by decide) ?_
  refine rangeCons 698 705 340068397 prime_340068397 (by decide) (by decide) ?_
  refine rangeCons 699 705 341532119 prime_341532119 (by decide) (by decide) ?_
  refine rangeCons 700 705 343000003 prime_343000003 (by decide) (by decide) ?_
  refine rangeCons 701 705 344472103 prime_344472103 (by decide) (by decide) ?_
  refine rangeCons 702 705 345948431 prime_345948431 (by decide) (by decide) ?_
  refine rangeCons 703 705 347428931 prime_347428931 (by decide) (by decide) ?_
  refine rangeCons 704 705 348913673 prime_348913673 (by decide) (by decide) ?_
  exact rangeEmpty 705

private theorem certified_705_720 : CertifiedRange 705 721 := by
  refine rangeCons 705 721 350402639 prime_350402639 (by decide) (by decide) ?_
  refine rangeCons 706 721 351895853 prime_351895853 (by decide) (by decide) ?_
  refine rangeCons 707 721 353393317 prime_353393317 (by decide) (by decide) ?_
  refine rangeCons 708 721 354894923 prime_354894923 (by decide) (by decide) ?_
  refine rangeCons 709 721 356400839 prime_356400839 (by decide) (by decide) ?_
  refine rangeCons 710 721 357911033 prime_357911033 (by decide) (by decide) ?_
  refine rangeCons 711 721 359425447 prime_359425447 (by decide) (by decide) ?_
  refine rangeCons 712 721 360944131 prime_360944131 (by decide) (by decide) ?_
  refine rangeCons 713 721 362467109 prime_362467109 (by decide) (by decide) ?_
  refine rangeCons 714 721 363994349 prime_363994349 (by decide) (by decide) ?_
  refine rangeCons 715 721 365525879 prime_365525879 (by decide) (by decide) ?_
  refine rangeCons 716 721 367061701 prime_367061701 (by decide) (by decide) ?_
  refine rangeCons 717 721 368601817 prime_368601817 (by decide) (by decide) ?_
  refine rangeCons 718 721 370146241 prime_370146241 (by decide) (by decide) ?_
  refine rangeCons 719 721 371695003 prime_371695003 (by decide) (by decide) ?_
  refine rangeCons 720 721 373248011 prime_373248011 (by decide) (by decide) ?_
  exact rangeEmpty 721

private theorem certified_721_736 : CertifiedRange 721 737 := by
  refine rangeCons 721 737 374805391 prime_374805391 (by decide) (by decide) ?_
  refine rangeCons 722 737 376367053 prime_376367053 (by decide) (by decide) ?_
  refine rangeCons 723 737 377933093 prime_377933093 (by decide) (by decide) ?_
  refine rangeCons 724 737 379503431 prime_379503431 (by decide) (by decide) ?_
  refine rangeCons 725 737 381078127 prime_381078127 (by decide) (by decide) ?_
  refine rangeCons 726 737 382657183 prime_382657183 (by decide) (by decide) ?_
  refine rangeCons 727 737 384240607 prime_384240607 (by decide) (by decide) ?_
  refine rangeCons 728 737 385828357 prime_385828357 (by decide) (by decide) ?_
  refine rangeCons 729 737 387420499 prime_387420499 (by decide) (by decide) ?_
  refine rangeCons 730 737 389017007 prime_389017007 (by decide) (by decide) ?_
  refine rangeCons 731 737 390617923 prime_390617923 (by decide) (by decide) ?_
  refine rangeCons 732 737 392223197 prime_392223197 (by decide) (by decide) ?_
  refine rangeCons 733 737 393832843 prime_393832843 (by decide) (by decide) ?_
  refine rangeCons 734 737 395446907 prime_395446907 (by decide) (by decide) ?_
  refine rangeCons 735 737 397065433 prime_397065433 (by decide) (by decide) ?_
  refine rangeCons 736 737 398688271 prime_398688271 (by decide) (by decide) ?_
  exact rangeEmpty 737

private theorem certified_737_752 : CertifiedRange 737 753 := by
  refine rangeCons 737 753 400315567 prime_400315567 (by decide) (by decide) ?_
  refine rangeCons 738 753 401947277 prime_401947277 (by decide) (by decide) ?_
  refine rangeCons 739 753 403583431 prime_403583431 (by decide) (by decide) ?_
  refine rangeCons 740 753 405224041 prime_405224041 (by decide) (by decide) ?_
  refine rangeCons 741 753 406869031 prime_406869031 (by decide) (by decide) ?_
  refine rangeCons 742 753 408518531 prime_408518531 (by decide) (by decide) ?_
  refine rangeCons 743 753 410172419 prime_410172419 (by decide) (by decide) ?_
  refine rangeCons 744 753 411830803 prime_411830803 (by decide) (by decide) ?_
  refine rangeCons 745 753 413493631 prime_413493631 (by decide) (by decide) ?_
  refine rangeCons 746 753 415160951 prime_415160951 (by decide) (by decide) ?_
  refine rangeCons 747 753 416832737 prime_416832737 (by decide) (by decide) ?_
  refine rangeCons 748 753 418508999 prime_418508999 (by decide) (by decide) ?_
  refine rangeCons 749 753 420189761 prime_420189761 (by decide) (by decide) ?_
  refine rangeCons 750 753 421875007 prime_421875007 (by decide) (by decide) ?_
  refine rangeCons 751 753 423564763 prime_423564763 (by decide) (by decide) ?_
  refine rangeCons 752 753 425259041 prime_425259041 (by decide) (by decide) ?_
  exact rangeEmpty 753

private theorem certified_753_768 : CertifiedRange 753 769 := by
  refine rangeCons 753 769 426957779 prime_426957779 (by decide) (by decide) ?_
  refine rangeCons 754 769 428661067 prime_428661067 (by decide) (by decide) ?_
  refine rangeCons 755 769 430368899 prime_430368899 (by decide) (by decide) ?_
  refine rangeCons 756 769 432081229 prime_432081229 (by decide) (by decide) ?_
  refine rangeCons 757 769 433798103 prime_433798103 (by decide) (by decide) ?_
  refine rangeCons 758 769 435519517 prime_435519517 (by decide) (by decide) ?_
  refine rangeCons 759 769 437245493 prime_437245493 (by decide) (by decide) ?_
  refine rangeCons 760 769 438976003 prime_438976003 (by decide) (by decide) ?_
  refine rangeCons 761 769 440711083 prime_440711083 (by decide) (by decide) ?_
  refine rangeCons 762 769 442450733 prime_442450733 (by decide) (by decide) ?_
  refine rangeCons 763 769 444194969 prime_444194969 (by decide) (by decide) ?_
  refine rangeCons 764 769 445943747 prime_445943747 (by decide) (by decide) ?_
  refine rangeCons 765 769 447697147 prime_447697147 (by decide) (by decide) ?_
  refine rangeCons 766 769 449455099 prime_449455099 (by decide) (by decide) ?_
  refine rangeCons 767 769 451217729 prime_451217729 (by decide) (by decide) ?_
  refine rangeCons 768 769 452984849 prime_452984849 (by decide) (by decide) ?_
  exact rangeEmpty 769

private theorem certified_769_784 : CertifiedRange 769 785 := by
  refine rangeCons 769 785 454756619 prime_454756619 (by decide) (by decide) ?_
  refine rangeCons 770 785 456533009 prime_456533009 (by decide) (by decide) ?_
  refine rangeCons 771 785 458314027 prime_458314027 (by decide) (by decide) ?_
  refine rangeCons 772 785 460099681 prime_460099681 (by decide) (by decide) ?_
  refine rangeCons 773 785 461889919 prime_461889919 (by decide) (by decide) ?_
  refine rangeCons 774 785 463684861 prime_463684861 (by decide) (by decide) ?_
  refine rangeCons 775 785 465484421 prime_465484421 (by decide) (by decide) ?_
  refine rangeCons 776 785 467288593 prime_467288593 (by decide) (by decide) ?_
  refine rangeCons 777 785 469097437 prime_469097437 (by decide) (by decide) ?_
  refine rangeCons 778 785 470910971 prime_470910971 (by decide) (by decide) ?_
  refine rangeCons 779 785 472729193 prime_472729193 (by decide) (by decide) ?_
  refine rangeCons 780 785 474552007 prime_474552007 (by decide) (by decide) ?_
  refine rangeCons 781 785 476379557 prime_476379557 (by decide) (by decide) ?_
  refine rangeCons 782 785 478211771 prime_478211771 (by decide) (by decide) ?_
  refine rangeCons 783 785 480048691 prime_480048691 (by decide) (by decide) ?_
  refine rangeCons 784 785 481890307 prime_481890307 (by decide) (by decide) ?_
  exact rangeEmpty 785

private theorem certified_785_800 : CertifiedRange 785 801 := by
  refine rangeCons 785 801 483736639 prime_483736639 (by decide) (by decide) ?_
  refine rangeCons 786 801 485587679 prime_485587679 (by decide) (by decide) ?_
  refine rangeCons 787 801 487443413 prime_487443413 (by decide) (by decide) ?_
  refine rangeCons 788 801 489303883 prime_489303883 (by decide) (by decide) ?_
  refine rangeCons 789 801 491169079 prime_491169079 (by decide) (by decide) ?_
  refine rangeCons 790 801 493039031 prime_493039031 (by decide) (by decide) ?_
  refine rangeCons 791 801 494913697 prime_494913697 (by decide) (by decide) ?_
  refine rangeCons 792 801 496793119 prime_496793119 (by decide) (by decide) ?_
  refine rangeCons 793 801 498677297 prime_498677297 (by decide) (by decide) ?_
  refine rangeCons 794 801 500566193 prime_500566193 (by decide) (by decide) ?_
  refine rangeCons 795 801 502459897 prime_502459897 (by decide) (by decide) ?_
  refine rangeCons 796 801 504358399 prime_504358399 (by decide) (by decide) ?_
  refine rangeCons 797 801 506261597 prime_506261597 (by decide) (by decide) ?_
  refine rangeCons 798 801 508169609 prime_508169609 (by decide) (by decide) ?_
  refine rangeCons 799 801 510082403 prime_510082403 (by decide) (by decide) ?_
  refine rangeCons 800 801 512000009 prime_512000009 (by decide) (by decide) ?_
  exact rangeEmpty 801

private theorem certified_801_816 : CertifiedRange 801 817 := by
  refine rangeCons 801 817 513922403 prime_513922403 (by decide) (by decide) ?_
  refine rangeCons 802 817 515849669 prime_515849669 (by decide) (by decide) ?_
  refine rangeCons 803 817 517781633 prime_517781633 (by decide) (by decide) ?_
  refine rangeCons 804 817 519718471 prime_519718471 (by decide) (by decide) ?_
  refine rangeCons 805 817 521660131 prime_521660131 (by decide) (by decide) ?_
  refine rangeCons 806 817 523606621 prime_523606621 (by decide) (by decide) ?_
  refine rangeCons 807 817 525557947 prime_525557947 (by decide) (by decide) ?_
  refine rangeCons 808 817 527514149 prime_527514149 (by decide) (by decide) ?_
  refine rangeCons 809 817 529475159 prime_529475159 (by decide) (by decide) ?_
  refine rangeCons 810 817 531441007 prime_531441007 (by decide) (by decide) ?_
  refine rangeCons 811 817 533411741 prime_533411741 (by decide) (by decide) ?_
  refine rangeCons 812 817 535387331 prime_535387331 (by decide) (by decide) ?_
  refine rangeCons 813 817 537367829 prime_537367829 (by decide) (by decide) ?_
  refine rangeCons 814 817 539353163 prime_539353163 (by decide) (by decide) ?_
  refine rangeCons 815 817 541343381 prime_541343381 (by decide) (by decide) ?_
  refine rangeCons 816 817 543338507 prime_543338507 (by decide) (by decide) ?_
  exact rangeEmpty 817

private theorem certified_817_832 : CertifiedRange 817 833 := by
  refine rangeCons 817 833 545338517 prime_545338517 (by decide) (by decide) ?_
  refine rangeCons 818 833 547343449 prime_547343449 (by decide) (by decide) ?_
  refine rangeCons 819 833 549353261 prime_549353261 (by decide) (by decide) ?_
  refine rangeCons 820 833 551368007 prime_551368007 (by decide) (by decide) ?_
  refine rangeCons 821 833 553387693 prime_553387693 (by decide) (by decide) ?_
  refine rangeCons 822 833 555412261 prime_555412261 (by decide) (by decide) ?_
  refine rangeCons 823 833 557441789 prime_557441789 (by decide) (by decide) ?_
  refine rangeCons 824 833 559476227 prime_559476227 (by decide) (by decide) ?_
  refine rangeCons 825 833 561515651 prime_561515651 (by decide) (by decide) ?_
  refine rangeCons 826 833 563559989 prime_563559989 (by decide) (by decide) ?_
  refine rangeCons 827 833 565609339 prime_565609339 (by decide) (by decide) ?_
  refine rangeCons 828 833 567663557 prime_567663557 (by decide) (by decide) ?_
  refine rangeCons 829 833 569722823 prime_569722823 (by decide) (by decide) ?_
  refine rangeCons 830 833 571787057 prime_571787057 (by decide) (by decide) ?_
  refine rangeCons 831 833 573856193 prime_573856193 (by decide) (by decide) ?_
  refine rangeCons 832 833 575930387 prime_575930387 (by decide) (by decide) ?_
  exact rangeEmpty 833

private theorem certified_833_848 : CertifiedRange 833 849 := by
  refine rangeCons 833 849 578009543 prime_578009543 (by decide) (by decide) ?_
  refine rangeCons 834 849 580093721 prime_580093721 (by decide) (by decide) ?_
  refine rangeCons 835 849 582182879 prime_582182879 (by decide) (by decide) ?_
  refine rangeCons 836 849 584277107 prime_584277107 (by decide) (by decide) ?_
  refine rangeCons 837 849 586376281 prime_586376281 (by decide) (by decide) ?_
  refine rangeCons 838 849 588480479 prime_588480479 (by decide) (by decide) ?_
  refine rangeCons 839 849 590589721 prime_590589721 (by decide) (by decide) ?_
  refine rangeCons 840 849 592704053 prime_592704053 (by decide) (by decide) ?_
  refine rangeCons 841 849 594823337 prime_594823337 (by decide) (by decide) ?_
  refine rangeCons 842 849 596947691 prime_596947691 (by decide) (by decide) ?_
  refine rangeCons 843 849 599077121 prime_599077121 (by decide) (by decide) ?_
  refine rangeCons 844 849 601211629 prime_601211629 (by decide) (by decide) ?_
  refine rangeCons 845 849 603351163 prime_603351163 (by decide) (by decide) ?_
  refine rangeCons 846 849 605495767 prime_605495767 (by decide) (by decide) ?_
  refine rangeCons 847 849 607645429 prime_607645429 (by decide) (by decide) ?_
  refine rangeCons 848 849 609800239 prime_609800239 (by decide) (by decide) ?_
  exact rangeEmpty 849

private theorem certified_849_864 : CertifiedRange 849 865 := by
  refine rangeCons 849 865 611960123 prime_611960123 (by decide) (by decide) ?_
  refine rangeCons 850 865 614125021 prime_614125021 (by decide) (by decide) ?_
  refine rangeCons 851 865 616295063 prime_616295063 (by decide) (by decide) ?_
  refine rangeCons 852 865 618470213 prime_618470213 (by decide) (by decide) ?_
  refine rangeCons 853 865 620650483 prime_620650483 (by decide) (by decide) ?_
  refine rangeCons 854 865 622835881 prime_622835881 (by decide) (by decide) ?_
  refine rangeCons 855 865 625026443 prime_625026443 (by decide) (by decide) ?_
  refine rangeCons 856 865 627222047 prime_627222047 (by decide) (by decide) ?_
  refine rangeCons 857 865 629422819 prime_629422819 (by decide) (by decide) ?_
  refine rangeCons 858 865 631628717 prime_631628717 (by decide) (by decide) ?_
  refine rangeCons 859 865 633839797 prime_633839797 (by decide) (by decide) ?_
  refine rangeCons 860 865 636056017 prime_636056017 (by decide) (by decide) ?_
  refine rangeCons 861 865 638277397 prime_638277397 (by decide) (by decide) ?_
  refine rangeCons 862 865 640503943 prime_640503943 (by decide) (by decide) ?_
  refine rangeCons 863 865 642735659 prime_642735659 (by decide) (by decide) ?_
  refine rangeCons 864 865 644972563 prime_644972563 (by decide) (by decide) ?_
  exact rangeEmpty 865

private theorem certified_865_880 : CertifiedRange 865 881 := by
  refine rangeCons 865 881 647214649 prime_647214649 (by decide) (by decide) ?_
  refine rangeCons 866 881 649461899 prime_649461899 (by decide) (by decide) ?_
  refine rangeCons 867 881 651714367 prime_651714367 (by decide) (by decide) ?_
  refine rangeCons 868 881 653972047 prime_653972047 (by decide) (by decide) ?_
  refine rangeCons 869 881 656234921 prime_656234921 (by decide) (by decide) ?_
  refine rangeCons 870 881 658503047 prime_658503047 (by decide) (by decide) ?_
  refine rangeCons 871 881 660776321 prime_660776321 (by decide) (by decide) ?_
  refine rangeCons 872 881 663054853 prime_663054853 (by decide) (by decide) ?_
  refine rangeCons 873 881 665338631 prime_665338631 (by decide) (by decide) ?_
  refine rangeCons 874 881 667627637 prime_667627637 (by decide) (by decide) ?_
  refine rangeCons 875 881 669921881 prime_669921881 (by decide) (by decide) ?_
  refine rangeCons 876 881 672221411 prime_672221411 (by decide) (by decide) ?_
  refine rangeCons 877 881 674526217 prime_674526217 (by decide) (by decide) ?_
  refine rangeCons 878 881 676836163 prime_676836163 (by decide) (by decide) ?_
  refine rangeCons 879 881 679151443 prime_679151443 (by decide) (by decide) ?_
  refine rangeCons 880 881 681472003 prime_681472003 (by decide) (by decide) ?_
  exact rangeEmpty 881

private theorem certified_881_896 : CertifiedRange 881 897 := by
  refine rangeCons 881 897 683797867 prime_683797867 (by decide) (by decide) ?_
  refine rangeCons 882 897 686128979 prime_686128979 (by decide) (by decide) ?_
  refine rangeCons 883 897 688465397 prime_688465397 (by decide) (by decide) ?_
  refine rangeCons 884 897 690807113 prime_690807113 (by decide) (by decide) ?_
  refine rangeCons 885 897 693154127 prime_693154127 (by decide) (by decide) ?_
  refine rangeCons 886 897 695506459 prime_695506459 (by decide) (by decide) ?_
  refine rangeCons 887 897 697864147 prime_697864147 (by decide) (by decide) ?_
  refine rangeCons 888 897 700227091 prime_700227091 (by decide) (by decide) ?_
  refine rangeCons 889 897 702595381 prime_702595381 (by decide) (by decide) ?_
  refine rangeCons 890 897 704969053 prime_704969053 (by decide) (by decide) ?_
  refine rangeCons 891 897 707347997 prime_707347997 (by decide) (by decide) ?_
  refine rangeCons 892 897 709732291 prime_709732291 (by decide) (by decide) ?_
  refine rangeCons 893 897 712122031 prime_712122031 (by decide) (by decide) ?_
  refine rangeCons 894 897 714516991 prime_714516991 (by decide) (by decide) ?_
  refine rangeCons 895 897 716917393 prime_716917393 (by decide) (by decide) ?_
  refine rangeCons 896 897 719323139 prime_719323139 (by decide) (by decide) ?_
  exact rangeEmpty 897

private theorem certified_897_912 : CertifiedRange 897 913 := by
  refine rangeCons 897 913 721734313 prime_721734313 (by decide) (by decide) ?_
  refine rangeCons 898 913 724150811 prime_724150811 (by decide) (by decide) ?_
  refine rangeCons 899 913 726572729 prime_726572729 (by decide) (by decide) ?_
  refine rangeCons 900 913 729000007 prime_729000007 (by decide) (by decide) ?_
  refine rangeCons 901 913 731432711 prime_731432711 (by decide) (by decide) ?_
  refine rangeCons 902 913 733870829 prime_733870829 (by decide) (by decide) ?_
  refine rangeCons 903 913 736314329 prime_736314329 (by decide) (by decide) ?_
  refine rangeCons 904 913 738763273 prime_738763273 (by decide) (by decide) ?_
  refine rangeCons 905 913 741217651 prime_741217651 (by decide) (by decide) ?_
  refine rangeCons 906 913 743677433 prime_743677433 (by decide) (by decide) ?_
  refine rangeCons 907 913 746142659 prime_746142659 (by decide) (by decide) ?_
  refine rangeCons 908 913 748613317 prime_748613317 (by decide) (by decide) ?_
  refine rangeCons 909 913 751089431 prime_751089431 (by decide) (by decide) ?_
  refine rangeCons 910 913 753571037 prime_753571037 (by decide) (by decide) ?_
  refine rangeCons 911 913 756058033 prime_756058033 (by decide) (by decide) ?_
  refine rangeCons 912 913 758550577 prime_758550577 (by decide) (by decide) ?_
  exact rangeEmpty 913

private theorem certified_913_928 : CertifiedRange 913 929 := by
  refine rangeCons 913 929 761048507 prime_761048507 (by decide) (by decide) ?_
  refine rangeCons 914 929 763551947 prime_763551947 (by decide) (by decide) ?_
  refine rangeCons 915 929 766060879 prime_766060879 (by decide) (by decide) ?_
  refine rangeCons 916 929 768575347 prime_768575347 (by decide) (by decide) ?_
  refine rangeCons 917 929 771095243 prime_771095243 (by decide) (by decide) ?_
  refine rangeCons 918 929 773620651 prime_773620651 (by decide) (by decide) ?_
  refine rangeCons 919 929 776151641 prime_776151641 (by decide) (by decide) ?_
  refine rangeCons 920 929 778688011 prime_778688011 (by decide) (by decide) ?_
  refine rangeCons 921 929 781229963 prime_781229963 (by decide) (by decide) ?_
  refine rangeCons 922 929 783777451 prime_783777451 (by decide) (by decide) ?_
  refine rangeCons 923 929 786330511 prime_786330511 (by decide) (by decide) ?_
  refine rangeCons 924 929 788889071 prime_788889071 (by decide) (by decide) ?_
  refine rangeCons 925 929 791453129 prime_791453129 (by decide) (by decide) ?_
  refine rangeCons 926 929 794022781 prime_794022781 (by decide) (by decide) ?_
  refine rangeCons 927 929 796597993 prime_796597993 (by decide) (by decide) ?_
  refine rangeCons 928 929 799178759 prime_799178759 (by decide) (by decide) ?_
  exact rangeEmpty 929

private theorem certified_929_944 : CertifiedRange 929 945 := by
  refine rangeCons 929 945 801765109 prime_801765109 (by decide) (by decide) ?_
  refine rangeCons 930 945 804357053 prime_804357053 (by decide) (by decide) ?_
  refine rangeCons 931 945 806954503 prime_806954503 (by decide) (by decide) ?_
  refine rangeCons 932 945 809557589 prime_809557589 (by decide) (by decide) ?_
  refine rangeCons 933 945 812166269 prime_812166269 (by decide) (by decide) ?_
  refine rangeCons 934 945 814780517 prime_814780517 (by decide) (by decide) ?_
  refine rangeCons 935 945 817400399 prime_817400399 (by decide) (by decide) ?_
  refine rangeCons 936 945 820025879 prime_820025879 (by decide) (by decide) ?_
  refine rangeCons 937 945 822656963 prime_822656963 (by decide) (by decide) ?_
  refine rangeCons 938 945 825293717 prime_825293717 (by decide) (by decide) ?_
  refine rangeCons 939 945 827936029 prime_827936029 (by decide) (by decide) ?_
  refine rangeCons 940 945 830584021 prime_830584021 (by decide) (by decide) ?_
  refine rangeCons 941 945 833237627 prime_833237627 (by decide) (by decide) ?_
  refine rangeCons 942 945 835896917 prime_835896917 (by decide) (by decide) ?_
  refine rangeCons 943 945 838561847 prime_838561847 (by decide) (by decide) ?_
  refine rangeCons 944 945 841232389 prime_841232389 (by decide) (by decide) ?_
  exact rangeEmpty 945

private theorem certified_945_960 : CertifiedRange 945 961 := by
  refine rangeCons 945 961 843908647 prime_843908647 (by decide) (by decide) ?_
  refine rangeCons 946 961 846590557 prime_846590557 (by decide) (by decide) ?_
  refine rangeCons 947 961 849278147 prime_849278147 (by decide) (by decide) ?_
  refine rangeCons 948 961 851971411 prime_851971411 (by decide) (by decide) ?_
  refine rangeCons 949 961 854670371 prime_854670371 (by decide) (by decide) ?_
  refine rangeCons 950 961 857375021 prime_857375021 (by decide) (by decide) ?_
  refine rangeCons 951 961 860085377 prime_860085377 (by decide) (by decide) ?_
  refine rangeCons 952 961 862801421 prime_862801421 (by decide) (by decide) ?_
  refine rangeCons 953 961 865523179 prime_865523179 (by decide) (by decide) ?_
  refine rangeCons 954 961 868250671 prime_868250671 (by decide) (by decide) ?_
  refine rangeCons 955 961 870983879 prime_870983879 (by decide) (by decide) ?_
  refine rangeCons 956 961 873722819 prime_873722819 (by decide) (by decide) ?_
  refine rangeCons 957 961 876467497 prime_876467497 (by decide) (by decide) ?_
  refine rangeCons 958 961 879217919 prime_879217919 (by decide) (by decide) ?_
  refine rangeCons 959 961 881974081 prime_881974081 (by decide) (by decide) ?_
  refine rangeCons 960 961 884736011 prime_884736011 (by decide) (by decide) ?_
  exact rangeEmpty 961

private theorem certified_961_976 : CertifiedRange 961 977 := by
  refine rangeCons 961 977 887503693 prime_887503693 (by decide) (by decide) ?_
  refine rangeCons 962 977 890277161 prime_890277161 (by decide) (by decide) ?_
  refine rangeCons 963 977 893056387 prime_893056387 (by decide) (by decide) ?_
  refine rangeCons 964 977 895841357 prime_895841357 (by decide) (by decide) ?_
  refine rangeCons 965 977 898632131 prime_898632131 (by decide) (by decide) ?_
  refine rangeCons 966 977 901428733 prime_901428733 (by decide) (by decide) ?_
  refine rangeCons 967 977 904231067 prime_904231067 (by decide) (by decide) ?_
  refine rangeCons 968 977 907039253 prime_907039253 (by decide) (by decide) ?_
  refine rangeCons 969 977 909853223 prime_909853223 (by decide) (by decide) ?_
  refine rangeCons 970 977 912673087 prime_912673087 (by decide) (by decide) ?_
  refine rangeCons 971 977 915498631 prime_915498631 (by decide) (by decide) ?_
  refine rangeCons 972 977 918330053 prime_918330053 (by decide) (by decide) ?_
  refine rangeCons 973 977 921167323 prime_921167323 (by decide) (by decide) ?_
  refine rangeCons 974 977 924010447 prime_924010447 (by decide) (by decide) ?_
  refine rangeCons 975 977 926859377 prime_926859377 (by decide) (by decide) ?_
  refine rangeCons 976 977 929714221 prime_929714221 (by decide) (by decide) ?_
  exact rangeEmpty 977

private theorem certified_977_992 : CertifiedRange 977 993 := by
  refine rangeCons 977 993 932574869 prime_932574869 (by decide) (by decide) ?_
  refine rangeCons 978 993 935441359 prime_935441359 (by decide) (by decide) ?_
  refine rangeCons 979 993 938313743 prime_938313743 (by decide) (by decide) ?_
  refine rangeCons 980 993 941192011 prime_941192011 (by decide) (by decide) ?_
  refine rangeCons 981 993 944076167 prime_944076167 (by decide) (by decide) ?_
  refine rangeCons 982 993 946966171 prime_946966171 (by decide) (by decide) ?_
  refine rangeCons 983 993 949862159 prime_949862159 (by decide) (by decide) ?_
  refine rangeCons 984 993 952763921 prime_952763921 (by decide) (by decide) ?_
  refine rangeCons 985 993 955671653 prime_955671653 (by decide) (by decide) ?_
  refine rangeCons 986 993 958585319 prime_958585319 (by decide) (by decide) ?_
  refine rangeCons 987 993 961504807 prime_961504807 (by decide) (by decide) ?_
  refine rangeCons 988 993 964430287 prime_964430287 (by decide) (by decide) ?_
  refine rangeCons 989 993 967361701 prime_967361701 (by decide) (by decide) ?_
  refine rangeCons 990 993 970299047 prime_970299047 (by decide) (by decide) ?_
  refine rangeCons 991 993 973242287 prime_973242287 (by decide) (by decide) ?_
  refine rangeCons 992 993 976191497 prime_976191497 (by decide) (by decide) ?_
  exact rangeEmpty 993

private theorem certified_993_1008 : CertifiedRange 993 1009 := by
  refine rangeCons 993 1009 979146659 prime_979146659 (by decide) (by decide) ?_
  refine rangeCons 994 1009 982107787 prime_982107787 (by decide) (by decide) ?_
  refine rangeCons 995 1009 985074919 prime_985074919 (by decide) (by decide) ?_
  refine rangeCons 996 1009 988047979 prime_988047979 (by decide) (by decide) ?_
  refine rangeCons 997 1009 991026979 prime_991026979 (by decide) (by decide) ?_
  refine rangeCons 998 1009 994012009 prime_994012009 (by decide) (by decide) ?_
  refine rangeCons 999 1009 997003043 prime_997003043 (by decide) (by decide) ?_
  refine rangeCons 1000 1009 1000000007 prime_1000000007 (by decide) (by decide) ?_
  refine rangeCons 1001 1009 1003003003 prime_1003003003 (by decide) (by decide) ?_
  refine rangeCons 1002 1009 1006012037 prime_1006012037 (by decide) (by decide) ?_
  refine rangeCons 1003 1009 1009027039 prime_1009027039 (by decide) (by decide) ?_
  refine rangeCons 1004 1009 1012048067 prime_1012048067 (by decide) (by decide) ?_
  refine rangeCons 1005 1009 1015075141 prime_1015075141 (by decide) (by decide) ?_
  refine rangeCons 1006 1009 1018108229 prime_1018108229 (by decide) (by decide) ?_
  refine rangeCons 1007 1009 1021147357 prime_1021147357 (by decide) (by decide) ?_
  refine rangeCons 1008 1009 1024192567 prime_1024192567 (by decide) (by decide) ?_
  exact rangeEmpty 1009

private theorem certified_1009_1024 : CertifiedRange 1009 1025 := by
  refine rangeCons 1009 1025 1027243769 prime_1027243769 (by decide) (by decide) ?_
  refine rangeCons 1010 1025 1030301021 prime_1030301021 (by decide) (by decide) ?_
  refine rangeCons 1011 1025 1033364333 prime_1033364333 (by decide) (by decide) ?_
  refine rangeCons 1012 1025 1036433743 prime_1036433743 (by decide) (by decide) ?_
  refine rangeCons 1013 1025 1039509227 prime_1039509227 (by decide) (by decide) ?_
  refine rangeCons 1014 1025 1042590749 prime_1042590749 (by decide) (by decide) ?_
  refine rangeCons 1015 1025 1045678379 prime_1045678379 (by decide) (by decide) ?_
  refine rangeCons 1016 1025 1048772099 prime_1048772099 (by decide) (by decide) ?_
  refine rangeCons 1017 1025 1051871917 prime_1051871917 (by decide) (by decide) ?_
  refine rangeCons 1018 1025 1054977877 prime_1054977877 (by decide) (by decide) ?_
  refine rangeCons 1019 1025 1058089889 prime_1058089889 (by decide) (by decide) ?_
  refine rangeCons 1020 1025 1061208011 prime_1061208011 (by decide) (by decide) ?_
  refine rangeCons 1021 1025 1064332267 prime_1064332267 (by decide) (by decide) ?_
  refine rangeCons 1022 1025 1067462681 prime_1067462681 (by decide) (by decide) ?_
  refine rangeCons 1023 1025 1070599169 prime_1070599169 (by decide) (by decide) ?_
  refine rangeCons 1024 1025 1073741827 prime_1073741827 (by decide) (by decide) ?_
  exact rangeEmpty 1025

/-- A prime lies strictly between consecutive cubes for every index through 1024. -/
theorem primeBetweenCubesPrefix (n : ℕ) (hlo : 1 ≤ n) (hhi : n ≤ 1024) :
    ∃ p : ℕ, n ^ 3 < p ∧ p < (n + 1) ^ 3 ∧ Nat.Prime p := by
  have cert : CertifiedRange 1 1025 :=
    (rangeJoin
      (rangeJoin
        (rangeJoin
          (rangeJoin
            (rangeJoin
              (rangeJoin certified_1_16 certified_17_32)
              (rangeJoin certified_33_48 certified_49_64))
            (rangeJoin
              (rangeJoin certified_65_80 certified_81_96)
              (rangeJoin certified_97_112 certified_113_128)))
          (rangeJoin
            (rangeJoin
              (rangeJoin certified_129_144 certified_145_160)
              (rangeJoin certified_161_176 certified_177_192))
            (rangeJoin
              (rangeJoin certified_193_208 certified_209_224)
              (rangeJoin certified_225_240 certified_241_256))))
        (rangeJoin
          (rangeJoin
            (rangeJoin
              (rangeJoin certified_257_272 certified_273_288)
              (rangeJoin certified_289_304 certified_305_320))
            (rangeJoin
              (rangeJoin certified_321_336 certified_337_352)
              (rangeJoin certified_353_368 certified_369_384)))
          (rangeJoin
            (rangeJoin
              (rangeJoin certified_385_400 certified_401_416)
              (rangeJoin certified_417_432 certified_433_448))
            (rangeJoin
              (rangeJoin certified_449_464 certified_465_480)
              (rangeJoin certified_481_496 certified_497_512)))))
      (rangeJoin
        (rangeJoin
          (rangeJoin
            (rangeJoin
              (rangeJoin certified_513_528 certified_529_544)
              (rangeJoin certified_545_560 certified_561_576))
            (rangeJoin
              (rangeJoin certified_577_592 certified_593_608)
              (rangeJoin certified_609_624 certified_625_640)))
          (rangeJoin
            (rangeJoin
              (rangeJoin certified_641_656 certified_657_672)
              (rangeJoin certified_673_688 certified_689_704))
            (rangeJoin
              (rangeJoin certified_705_720 certified_721_736)
              (rangeJoin certified_737_752 certified_753_768))))
        (rangeJoin
          (rangeJoin
            (rangeJoin
              (rangeJoin certified_769_784 certified_785_800)
              (rangeJoin certified_801_816 certified_817_832))
            (rangeJoin
              (rangeJoin certified_833_848 certified_849_864)
              (rangeJoin certified_865_880 certified_881_896)))
          (rangeJoin
            (rangeJoin
              (rangeJoin certified_897_912 certified_913_928)
              (rangeJoin certified_929_944 certified_945_960))
            (rangeJoin
              (rangeJoin certified_961_976 certified_977_992)
              (rangeJoin certified_993_1008 certified_1009_1024))))))
  exact cert n hlo (Nat.lt_succ_of_le hhi)

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred 1024 := by
  refine ⟨by norm_num, ?_⟩
  intro n hn h
  have hle : n ≤ 1024 := by exact_mod_cast h
  obtain ⟨p, hlo, hhi, hp⟩ := primeBetweenCubesPrefix n hn hle
  exact ⟨p, hp, hlo, hhi⟩

end SharpBounds
