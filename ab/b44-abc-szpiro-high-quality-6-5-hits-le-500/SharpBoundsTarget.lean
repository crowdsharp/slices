/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ab/b44-abc-szpiro-high-quality-6-5-hits-le-500/ (exclude .lake/) -/

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Sqrt
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Prime

namespace SharpBounds

/-- Count of High-Quality abc-Hits (a + b = c ≤ 500, gcd(a,b) = 1, c⁵ > rad(abc)⁶, i.e. q > 6/5) ≥ C (`|{(a,b) : 1 <= a < b, a+b <= 500, gcd(a,b)=1, (a+b)^5 > rad(ab(a+b))^6}| >= C  (4 -> sharp 6)`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ ((((Finset.Icc 1 500 ×ˢ Finset.Icc 1 500).filter (fun ab => ab.1 < ab.2 ∧ ab.1 + ab.2 ≤ 500 ∧ Nat.gcd ab.1 ab.2 = 1 ∧ (((ab.1 * ab.2 * (ab.1 + ab.2)).primeFactors.prod id) ^ 6 < (ab.1 + ab.2) ^ 5))).card : ℕ) : ℝ)

private theorem radical72 : (72 : ℕ).primeFactors = {2, 3} := by
  rw [show (72 : ℕ) = (2 : ℕ) ^ 3 * (3 : ℕ) ^ 2 by norm_num]
  rw [Nat.primeFactors_mul (a := (2 : ℕ) ^ 3) (b := (3 : ℕ) ^ 2) (by norm_num) (by norm_num),
    Nat.primeFactors_prime_pow (p := 2) (k := 3) (by norm_num) (by norm_num),
    Nat.primeFactors_prime_pow (p := 3) (k := 2) (by norm_num) (by norm_num)] <;> decide

private theorem radical6480 : (6480 : ℕ).primeFactors = {2, 3, 5} := by
  rw [show (6480 : ℕ) = (2 : ℕ) ^ 4 * (3 : ℕ) ^ 4 * (5 : ℕ) ^ 1 by norm_num]
  rw [Nat.primeFactors_mul (a := (2 : ℕ) ^ 4 * (3 : ℕ) ^ 4) (b := (5 : ℕ) ^ 1) (by norm_num) (by norm_num),
    Nat.primeFactors_mul (a := (2 : ℕ) ^ 4) (b := (3 : ℕ) ^ 4) (by norm_num) (by norm_num),
    Nat.primeFactors_prime_pow (p := 2) (k := 4) (by norm_num) (by norm_num),
    Nat.primeFactors_prime_pow (p := 3) (k := 4) (by norm_num) (by norm_num),
    Nat.primeFactors_prime_pow (p := 5) (k := 1) (by norm_num) (by norm_num)] <;> decide

private theorem radical48000 : (48000 : ℕ).primeFactors = {2, 3, 5} := by
  rw [show (48000 : ℕ) = (2 : ℕ) ^ 7 * (3 : ℕ) ^ 1 * (5 : ℕ) ^ 3 by norm_num]
  rw [Nat.primeFactors_mul (a := (2 : ℕ) ^ 7 * (3 : ℕ) ^ 1) (b := (5 : ℕ) ^ 3) (by norm_num) (by norm_num),
    Nat.primeFactors_mul (a := (2 : ℕ) ^ 7) (b := (3 : ℕ) ^ 1) (by norm_num) (by norm_num),
    Nat.primeFactors_prime_pow (p := 2) (k := 7) (by norm_num) (by norm_num),
    Nat.primeFactors_prime_pow (p := 3) (k := 1) (by norm_num) (by norm_num),
    Nat.primeFactors_prime_pow (p := 5) (k := 3) (by norm_num) (by norm_num)] <;> decide

private theorem radical58806 : (58806 : ℕ).primeFactors = {2, 3, 11} := by
  rw [show (58806 : ℕ) = (2 : ℕ) ^ 1 * (3 : ℕ) ^ 5 * (11 : ℕ) ^ 2 by norm_num]
  rw [Nat.primeFactors_mul (a := (2 : ℕ) ^ 1 * (3 : ℕ) ^ 5) (b := (11 : ℕ) ^ 2) (by norm_num) (by norm_num),
    Nat.primeFactors_mul (a := (2 : ℕ) ^ 1) (b := (3 : ℕ) ^ 5) (by norm_num) (by norm_num),
    Nat.primeFactors_prime_pow (p := 2) (k := 1) (by norm_num) (by norm_num),
    Nat.primeFactors_prime_pow (p := 3) (k := 5) (by norm_num) (by norm_num),
    Nat.primeFactors_prime_pow (p := 11) (k := 2) (by norm_num) (by norm_num)] <;> decide

private theorem radical808704 : (808704 : ℕ).primeFactors = {2, 3, 13} := by
  rw [show (808704 : ℕ) = (2 : ℕ) ^ 8 * (3 : ℕ) ^ 5 * (13 : ℕ) ^ 1 by norm_num]
  rw [Nat.primeFactors_mul (a := (2 : ℕ) ^ 8 * (3 : ℕ) ^ 5) (b := (13 : ℕ) ^ 1) (by norm_num) (by norm_num),
    Nat.primeFactors_mul (a := (2 : ℕ) ^ 8) (b := (3 : ℕ) ^ 5) (by norm_num) (by norm_num),
    Nat.primeFactors_prime_pow (p := 2) (k := 8) (by norm_num) (by norm_num),
    Nat.primeFactors_prime_pow (p := 3) (k := 5) (by norm_num) (by norm_num),
    Nat.primeFactors_prime_pow (p := 13) (k := 1) (by norm_num) (by norm_num)] <;> decide

private theorem radical83232 : (83232 : ℕ).primeFactors = {2, 3, 17} := by
  rw [show (83232 : ℕ) = (2 : ℕ) ^ 5 * (3 : ℕ) ^ 2 * (17 : ℕ) ^ 2 by norm_num]
  rw [Nat.primeFactors_mul (a := (2 : ℕ) ^ 5 * (3 : ℕ) ^ 2) (b := (17 : ℕ) ^ 2) (by norm_num) (by norm_num),
    Nat.primeFactors_mul (a := (2 : ℕ) ^ 5) (b := (3 : ℕ) ^ 2) (by norm_num) (by norm_num),
    Nat.primeFactors_prime_pow (p := 2) (k := 5) (by norm_num) (by norm_num),
    Nat.primeFactors_prime_pow (p := 3) (k := 2) (by norm_num) (by norm_num),
    Nat.primeFactors_prime_pow (p := 17) (k := 2) (by norm_num) (by norm_num)] <;> decide

private theorem hit1_8 :
    1 < (8 : ℕ) ∧ 1+8 ≤ 500 ∧ Nat.gcd 1 8 = 1 ∧
      ((1*8*(1+8)).primeFactors.prod id)^6 < (1+8)^5 := by
  have h := radical72
  change (1 * 8 * (1 + 8)).primeFactors = _ at h
  rw [h]
  decide

private theorem hit1_80 :
    1 < (80 : ℕ) ∧ 1+80 ≤ 500 ∧ Nat.gcd 1 80 = 1 ∧
      ((1*80*(1+80)).primeFactors.prod id)^6 < (1+80)^5 := by
  have h := radical6480
  change (1 * 80 * (1 + 80)).primeFactors = _ at h
  rw [h]
  decide

private theorem hit3_125 :
    3 < (125 : ℕ) ∧ 3+125 ≤ 500 ∧ Nat.gcd 3 125 = 1 ∧
      ((3*125*(3+125)).primeFactors.prod id)^6 < (3+125)^5 := by
  have h := radical48000
  change (3 * 125 * (3 + 125)).primeFactors = _ at h
  rw [h]
  decide

private theorem hit1_242 :
    1 < (242 : ℕ) ∧ 1+242 ≤ 500 ∧ Nat.gcd 1 242 = 1 ∧
      ((1*242*(1+242)).primeFactors.prod id)^6 < (1+242)^5 := by
  have h := radical58806
  change (1 * 242 * (1 + 242)).primeFactors = _ at h
  rw [h]
  decide

private theorem hit13_243 :
    13 < (243 : ℕ) ∧ 13+243 ≤ 500 ∧ Nat.gcd 13 243 = 1 ∧
      ((13*243*(13+243)).primeFactors.prod id)^6 < (13+243)^5 := by
  have h := radical808704
  change (13 * 243 * (13 + 243)).primeFactors = _ at h
  rw [h]
  decide

private theorem hit1_288 :
    1 < (288 : ℕ) ∧ 1+288 ≤ 500 ∧ Nat.gcd 1 288 = 1 ∧
      ((1*288*(1+288)).primeFactors.prod id)^6 < (1+288)^5 := by
  have h := radical83232
  change (1 * 288 * (1 + 288)).primeFactors = _ at h
  rw [h]
  decide

theorem target_bound : target_pred 6 := by
  unfold target_pred
  change ((6 : ℕ) : ℝ) ≤ (_ : ℝ)
  apply Nat.cast_le.mpr
  let witnesses : Finset (ℕ × ℕ) := {(1, 8), (1, 80), (3, 125), (1, 242), (13, 243), (1, 288)}
  calc
    6 = witnesses.card := by decide
    _ ≤ _ := Finset.card_le_card ?_
  intro z hz
  have cases : z = (1,8) ∨ z = (1,80) ∨ z = (3,125) ∨ z = (1,242) ∨ z = (13,243) ∨ z = (1,288) := by
    simpa [witnesses] using hz
  rw [Finset.mem_filter]
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by norm_num [Finset.mem_product, Finset.mem_Icc], hit1_8⟩
  · exact ⟨by norm_num [Finset.mem_product, Finset.mem_Icc], hit1_80⟩
  · exact ⟨by norm_num [Finset.mem_product, Finset.mem_Icc], hit3_125⟩
  · exact ⟨by norm_num [Finset.mem_product, Finset.mem_Icc], hit1_242⟩
  · exact ⟨by norm_num [Finset.mem_product, Finset.mem_Icc], hit13_243⟩
  · exact ⟨by norm_num [Finset.mem_product, Finset.mem_Icc], hit1_288⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
