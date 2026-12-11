/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ab/b40-abc-hit-count-coprime-c-le-200/ (exclude .lake/) -/

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Sqrt
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Prime

namespace SharpBounds

/-- Count of Coprime abc-Hits (1 ≤ a < b, a + b = c ≤ 200, rad(abc) < c) ≥ C (`|{(a, c) : 1 <= a < c - a, c <= 200, gcd(a, c) = 1, rad(a*(c-a)*c) < c}| >= C  (5 -> sharp 8)`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ ((((Finset.Icc 3 200 ×ˢ Finset.Icc 1 100).filter (fun ac => 2 * ac.2 < ac.1 ∧ Nat.Coprime ac.2 (ac.1 - ac.2) ∧ (((Finset.Icc 2 ac.1).filter (fun p => Nat.Prime p ∧ p ∣ (ac.2 * (ac.1 - ac.2) * ac.1))).prod id) < ac.1)).card : ℕ) : ℝ)

private theorem filteredRadical_le (n C : ℕ) (hn : n ≠ 0) :
    ((Finset.Icc 2 C).filter (fun p => Nat.Prime p ∧ p ∣ n)).prod id ≤
      n.primeFactors.prod id := by
  apply Finset.prod_le_prod_of_subset_of_one_le
  · intro p hp
    have hp' := (Finset.mem_filter.mp hp).2
    exact Nat.mem_primeFactors.mpr ⟨hp'.1,hp'.2,hn⟩
  · intro p hp _
    exact (Nat.mem_primeFactors.mp hp).1.one_lt.le

private theorem radical72 : (72 : ℕ).primeFactors = {2, 3} := by
  rw [show (72 : ℕ) = (2 : ℕ) ^ 3 * (3 : ℕ) ^ 2 by norm_num]
  rw [Nat.primeFactors_mul (a := (2 : ℕ) ^ 3) (b := (3 : ℕ) ^ 2) (by norm_num) (by norm_num),
    Nat.primeFactors_prime_pow (p := 2) (k := 3) (by norm_num) (by norm_num),
    Nat.primeFactors_prime_pow (p := 3) (k := 2) (by norm_num) (by norm_num)] <;> decide

private theorem radical4320 : (4320 : ℕ).primeFactors = {2, 3, 5} := by
  rw [show (4320 : ℕ) = (2 : ℕ) ^ 5 * (3 : ℕ) ^ 3 * (5 : ℕ) ^ 1 by norm_num]
  rw [Nat.primeFactors_mul (a := (2 : ℕ) ^ 5 * (3 : ℕ) ^ 3) (b := (5 : ℕ) ^ 1) (by norm_num) (by norm_num),
    Nat.primeFactors_mul (a := (2 : ℕ) ^ 5) (b := (3 : ℕ) ^ 3) (by norm_num) (by norm_num),
    Nat.primeFactors_prime_pow (p := 2) (k := 5) (by norm_num) (by norm_num),
    Nat.primeFactors_prime_pow (p := 3) (k := 3) (by norm_num) (by norm_num),
    Nat.primeFactors_prime_pow (p := 5) (k := 1) (by norm_num) (by norm_num)] <;> decide

private theorem radical2352 : (2352 : ℕ).primeFactors = {2, 3, 7} := by
  rw [show (2352 : ℕ) = (2 : ℕ) ^ 4 * (3 : ℕ) ^ 1 * (7 : ℕ) ^ 2 by norm_num]
  rw [Nat.primeFactors_mul (a := (2 : ℕ) ^ 4 * (3 : ℕ) ^ 1) (b := (7 : ℕ) ^ 2) (by norm_num) (by norm_num),
    Nat.primeFactors_mul (a := (2 : ℕ) ^ 4) (b := (3 : ℕ) ^ 1) (by norm_num) (by norm_num),
    Nat.primeFactors_prime_pow (p := 2) (k := 4) (by norm_num) (by norm_num),
    Nat.primeFactors_prime_pow (p := 3) (k := 1) (by norm_num) (by norm_num),
    Nat.primeFactors_prime_pow (p := 7) (k := 2) (by norm_num) (by norm_num)] <;> decide

private theorem radical4032 : (4032 : ℕ).primeFactors = {2, 3, 7} := by
  rw [show (4032 : ℕ) = (2 : ℕ) ^ 6 * (3 : ℕ) ^ 2 * (7 : ℕ) ^ 1 by norm_num]
  rw [Nat.primeFactors_mul (a := (2 : ℕ) ^ 6 * (3 : ℕ) ^ 2) (b := (7 : ℕ) ^ 1) (by norm_num) (by norm_num),
    Nat.primeFactors_mul (a := (2 : ℕ) ^ 6) (b := (3 : ℕ) ^ 2) (by norm_num) (by norm_num),
    Nat.primeFactors_prime_pow (p := 2) (k := 6) (by norm_num) (by norm_num),
    Nat.primeFactors_prime_pow (p := 3) (k := 2) (by norm_num) (by norm_num),
    Nat.primeFactors_prime_pow (p := 7) (k := 1) (by norm_num) (by norm_num)] <;> decide

private theorem radical6480 : (6480 : ℕ).primeFactors = {2, 3, 5} := by
  rw [show (6480 : ℕ) = (2 : ℕ) ^ 4 * (3 : ℕ) ^ 4 * (5 : ℕ) ^ 1 by norm_num]
  rw [Nat.primeFactors_mul (a := (2 : ℕ) ^ 4 * (3 : ℕ) ^ 4) (b := (5 : ℕ) ^ 1) (by norm_num) (by norm_num),
    Nat.primeFactors_mul (a := (2 : ℕ) ^ 4) (b := (3 : ℕ) ^ 4) (by norm_num) (by norm_num),
    Nat.primeFactors_prime_pow (p := 2) (k := 4) (by norm_num) (by norm_num),
    Nat.primeFactors_prime_pow (p := 3) (k := 4) (by norm_num) (by norm_num),
    Nat.primeFactors_prime_pow (p := 5) (k := 1) (by norm_num) (by norm_num)] <;> decide

private theorem radical127008 : (127008 : ℕ).primeFactors = {2, 3, 7} := by
  rw [show (127008 : ℕ) = (2 : ℕ) ^ 5 * (3 : ℕ) ^ 4 * (7 : ℕ) ^ 2 by norm_num]
  rw [Nat.primeFactors_mul (a := (2 : ℕ) ^ 5 * (3 : ℕ) ^ 4) (b := (7 : ℕ) ^ 2) (by norm_num) (by norm_num),
    Nat.primeFactors_mul (a := (2 : ℕ) ^ 5) (b := (3 : ℕ) ^ 4) (by norm_num) (by norm_num),
    Nat.primeFactors_prime_pow (p := 2) (k := 5) (by norm_num) (by norm_num),
    Nat.primeFactors_prime_pow (p := 3) (k := 4) (by norm_num) (by norm_num),
    Nat.primeFactors_prime_pow (p := 7) (k := 2) (by norm_num) (by norm_num)] <;> decide

private theorem radical60500 : (60500 : ℕ).primeFactors = {2, 5, 11} := by
  rw [show (60500 : ℕ) = (2 : ℕ) ^ 2 * (5 : ℕ) ^ 3 * (11 : ℕ) ^ 2 by norm_num]
  rw [Nat.primeFactors_mul (a := (2 : ℕ) ^ 2 * (5 : ℕ) ^ 3) (b := (11 : ℕ) ^ 2) (by norm_num) (by norm_num),
    Nat.primeFactors_mul (a := (2 : ℕ) ^ 2) (b := (5 : ℕ) ^ 3) (by norm_num) (by norm_num),
    Nat.primeFactors_prime_pow (p := 2) (k := 2) (by norm_num) (by norm_num),
    Nat.primeFactors_prime_pow (p := 5) (k := 3) (by norm_num) (by norm_num),
    Nat.primeFactors_prime_pow (p := 11) (k := 2) (by norm_num) (by norm_num)] <;> decide

private theorem radical48000 : (48000 : ℕ).primeFactors = {2, 3, 5} := by
  rw [show (48000 : ℕ) = (2 : ℕ) ^ 7 * (3 : ℕ) ^ 1 * (5 : ℕ) ^ 3 by norm_num]
  rw [Nat.primeFactors_mul (a := (2 : ℕ) ^ 7 * (3 : ℕ) ^ 1) (b := (5 : ℕ) ^ 3) (by norm_num) (by norm_num),
    Nat.primeFactors_mul (a := (2 : ℕ) ^ 7) (b := (3 : ℕ) ^ 1) (by norm_num) (by norm_num),
    Nat.primeFactors_prime_pow (p := 2) (k := 7) (by norm_num) (by norm_num),
    Nat.primeFactors_prime_pow (p := 3) (k := 1) (by norm_num) (by norm_num),
    Nat.primeFactors_prime_pow (p := 5) (k := 3) (by norm_num) (by norm_num)] <;> decide

private theorem hit9_1 :
    2 * 1 < (9 : ℕ) ∧ Nat.Coprime 1 (9-1) ∧
      (((Finset.Icc 2 9).filter (fun p => Nat.Prime p ∧ p ∣ 1*(9-1)*9)).prod id) < 9 := by
  refine ⟨by decide, by decide, ?_⟩
  have bound := filteredRadical_le (1*(9-1)*9) 9 (by decide)
  have h := radical72
  change (1*(9-1)*9).primeFactors = _ at h
  rw [h] at bound
  exact bound.trans_lt (by decide)

private theorem hit32_5 :
    2 * 5 < (32 : ℕ) ∧ Nat.Coprime 5 (32-5) ∧
      (((Finset.Icc 2 32).filter (fun p => Nat.Prime p ∧ p ∣ 5*(32-5)*32)).prod id) < 32 := by
  refine ⟨by decide, by decide, ?_⟩
  have bound := filteredRadical_le (5*(32-5)*32) 32 (by decide)
  have h := radical4320
  change (5*(32-5)*32).primeFactors = _ at h
  rw [h] at bound
  exact bound.trans_lt (by decide)

private theorem hit49_1 :
    2 * 1 < (49 : ℕ) ∧ Nat.Coprime 1 (49-1) ∧
      (((Finset.Icc 2 49).filter (fun p => Nat.Prime p ∧ p ∣ 1*(49-1)*49)).prod id) < 49 := by
  refine ⟨by decide, by decide, ?_⟩
  have bound := filteredRadical_le (1*(49-1)*49) 49 (by decide)
  have h := radical2352
  change (1*(49-1)*49).primeFactors = _ at h
  rw [h] at bound
  exact bound.trans_lt (by decide)

private theorem hit64_1 :
    2 * 1 < (64 : ℕ) ∧ Nat.Coprime 1 (64-1) ∧
      (((Finset.Icc 2 64).filter (fun p => Nat.Prime p ∧ p ∣ 1*(64-1)*64)).prod id) < 64 := by
  refine ⟨by decide, by decide, ?_⟩
  have bound := filteredRadical_le (1*(64-1)*64) 64 (by decide)
  have h := radical4032
  change (1*(64-1)*64).primeFactors = _ at h
  rw [h] at bound
  exact bound.trans_lt (by decide)

private theorem hit81_1 :
    2 * 1 < (81 : ℕ) ∧ Nat.Coprime 1 (81-1) ∧
      (((Finset.Icc 2 81).filter (fun p => Nat.Prime p ∧ p ∣ 1*(81-1)*81)).prod id) < 81 := by
  refine ⟨by decide, by decide, ?_⟩
  have bound := filteredRadical_le (1*(81-1)*81) 81 (by decide)
  have h := radical6480
  change (1*(81-1)*81).primeFactors = _ at h
  rw [h] at bound
  exact bound.trans_lt (by decide)

private theorem hit81_32 :
    2 * 32 < (81 : ℕ) ∧ Nat.Coprime 32 (81-32) ∧
      (((Finset.Icc 2 81).filter (fun p => Nat.Prime p ∧ p ∣ 32*(81-32)*81)).prod id) < 81 := by
  refine ⟨by decide, by decide, ?_⟩
  have bound := filteredRadical_le (32*(81-32)*81) 81 (by decide)
  have h := radical127008
  change (32*(81-32)*81).primeFactors = _ at h
  rw [h] at bound
  exact bound.trans_lt (by decide)

private theorem hit125_4 :
    2 * 4 < (125 : ℕ) ∧ Nat.Coprime 4 (125-4) ∧
      (((Finset.Icc 2 125).filter (fun p => Nat.Prime p ∧ p ∣ 4*(125-4)*125)).prod id) < 125 := by
  refine ⟨by decide, by decide, ?_⟩
  have bound := filteredRadical_le (4*(125-4)*125) 125 (by decide)
  have h := radical60500
  change (4*(125-4)*125).primeFactors = _ at h
  rw [h] at bound
  exact bound.trans_lt (by decide)

private theorem hit128_3 :
    2 * 3 < (128 : ℕ) ∧ Nat.Coprime 3 (128-3) ∧
      (((Finset.Icc 2 128).filter (fun p => Nat.Prime p ∧ p ∣ 3*(128-3)*128)).prod id) < 128 := by
  refine ⟨by decide, by decide, ?_⟩
  have bound := filteredRadical_le (3*(128-3)*128) 128 (by decide)
  have h := radical48000
  change (3*(128-3)*128).primeFactors = _ at h
  rw [h] at bound
  exact bound.trans_lt (by decide)

theorem target_bound : target_pred 8 := by
  unfold target_pred
  change ((8 : ℕ) : ℝ) ≤ (_ : ℝ)
  apply Nat.cast_le.mpr
  let witnesses : Finset (ℕ × ℕ) := {(9, 1), (32, 5), (49, 1), (64, 1), (81, 1), (81, 32), (125, 4), (128, 3)}
  calc
    8 = witnesses.card := by decide
    _ ≤ _ := Finset.card_le_card ?_
  intro z hz
  have cases : z = (9,1) ∨ z = (32,5) ∨ z = (49,1) ∨ z = (64,1) ∨ z = (81,1) ∨ z = (81,32) ∨ z = (125,4) ∨ z = (128,3) := by
    simpa [witnesses] using hz
  rw [Finset.mem_filter]
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by norm_num [Finset.mem_product, Finset.mem_Icc], hit9_1⟩
  · exact ⟨by norm_num [Finset.mem_product, Finset.mem_Icc], hit32_5⟩
  · exact ⟨by norm_num [Finset.mem_product, Finset.mem_Icc], hit49_1⟩
  · exact ⟨by norm_num [Finset.mem_product, Finset.mem_Icc], hit64_1⟩
  · exact ⟨by norm_num [Finset.mem_product, Finset.mem_Icc], hit81_1⟩
  · exact ⟨by norm_num [Finset.mem_product, Finset.mem_Icc], hit81_32⟩
  · exact ⟨by norm_num [Finset.mem_product, Finset.mem_Icc], hit125_4⟩
  · exact ⟨by norm_num [Finset.mem_product, Finset.mem_Icc], hit128_3⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
