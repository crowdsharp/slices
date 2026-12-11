/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ca/b39-carmichael-3prime-count-le-100000-lower/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.NumberTheory.CarmichaelNumber
import Mathlib.Tactic.NormNum.Prime

open Classical

namespace SharpBounds

/-- Count of 3-Prime Carmichael Numbers C₃(100,000) = #{n ≤ 10⁵ Carmichael : ω(n) = 3} ≥ C (`C_3(100000) = |{3 <= n <= 100000 Carmichael : omega(n) = 3}| >= C  (exact count = 12 of the 16)`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ ((((Finset.Icc 3 100000).filter (fun n => ¬ Nat.Prime n ∧ Squarefree n ∧ (((Finset.Icc 2 n).filter (fun p => Nat.Prime p ∧ p ∣ n)).card) = 3 ∧ ∀ p ∈ (Finset.Icc 2 n).filter Nat.Prime, p ∣ n → (p - 1) ∣ (n - 1))).card : ℕ) : ℝ)

private theorem factors_as_interval {n : ℕ} (hn : 0 < n) :
    ((Finset.Icc 2 n).filter (fun p => Nat.Prime p ∧ p ∣ n)) = n.primeFactors := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_primeFactors, and_true]
  constructor
  · rintro ⟨_, hp, hd⟩
    exact ⟨hp, hd, hn.ne'⟩
  · rintro ⟨hp, hd, _⟩
    exact ⟨⟨hp.two_le, Nat.le_of_dvd hn hd⟩, hp, hd⟩

private theorem factor_dvd {n p : ℕ} (h : Nat.Prime p) (hd : p ∣ n) (hn : 0 < n) :
    p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨h, hd, hn.ne'⟩

private theorem data_561 :
    ¬ Nat.Prime 561 ∧ Squarefree 561 ∧
    (∀ p ∈ (561 : ℕ).primeFactors, (p - 1) ∣ (561 - 1)) ∧ (561 : ℕ).primeFactors.card = 3 := by
  have hp3 : Nat.Prime 3 := by norm_num
  have hp11 : Nat.Prime 11 := by norm_num
  have hp17 : Nat.Prime 17 := by norm_num
  have hfac : (561 : ℕ).primeFactors = {3, 11, 17} := by
    rw [show (561 : ℕ) = 3 * 11 * 17 by rfl]
    repeat rw [Nat.primeFactors_mul (by norm_num) (by norm_num)]
    ext p
    simp [hp3.primeFactors, hp11.primeFactors, hp17.primeFactors, or_assoc]
  refine ⟨by norm_num, ?_, ?_, ?_⟩
  · rw [show (561 : ℕ) = 3 * 11 * 17 by rfl]
    simp only [Nat.squarefree_mul_iff, hp3.squarefree, hp11.squarefree, hp17.squarefree, true_and, and_true]
    decide
  · intro p hp
    rw [hfac] at hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with h | h | h <;> subst p <;> norm_num
  · rw [hfac]
    decide

private theorem data_1105 :
    ¬ Nat.Prime 1105 ∧ Squarefree 1105 ∧
    (∀ p ∈ (1105 : ℕ).primeFactors, (p - 1) ∣ (1105 - 1)) ∧ (1105 : ℕ).primeFactors.card = 3 := by
  have hp5 : Nat.Prime 5 := by norm_num
  have hp13 : Nat.Prime 13 := by norm_num
  have hp17 : Nat.Prime 17 := by norm_num
  have hfac : (1105 : ℕ).primeFactors = {5, 13, 17} := by
    rw [show (1105 : ℕ) = 5 * 13 * 17 by rfl]
    repeat rw [Nat.primeFactors_mul (by norm_num) (by norm_num)]
    ext p
    simp [hp5.primeFactors, hp13.primeFactors, hp17.primeFactors, or_assoc]
  refine ⟨by norm_num, ?_, ?_, ?_⟩
  · rw [show (1105 : ℕ) = 5 * 13 * 17 by rfl]
    simp only [Nat.squarefree_mul_iff, hp5.squarefree, hp13.squarefree, hp17.squarefree, true_and, and_true]
    decide
  · intro p hp
    rw [hfac] at hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with h | h | h <;> subst p <;> norm_num
  · rw [hfac]
    decide

private theorem data_1729 :
    ¬ Nat.Prime 1729 ∧ Squarefree 1729 ∧
    (∀ p ∈ (1729 : ℕ).primeFactors, (p - 1) ∣ (1729 - 1)) ∧ (1729 : ℕ).primeFactors.card = 3 := by
  have hp7 : Nat.Prime 7 := by norm_num
  have hp13 : Nat.Prime 13 := by norm_num
  have hp19 : Nat.Prime 19 := by norm_num
  have hfac : (1729 : ℕ).primeFactors = {7, 13, 19} := by
    rw [show (1729 : ℕ) = 7 * 13 * 19 by rfl]
    repeat rw [Nat.primeFactors_mul (by norm_num) (by norm_num)]
    ext p
    simp [hp7.primeFactors, hp13.primeFactors, hp19.primeFactors, or_assoc]
  refine ⟨by norm_num, ?_, ?_, ?_⟩
  · rw [show (1729 : ℕ) = 7 * 13 * 19 by rfl]
    simp only [Nat.squarefree_mul_iff, hp7.squarefree, hp13.squarefree, hp19.squarefree, true_and, and_true]
    decide
  · intro p hp
    rw [hfac] at hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with h | h | h <;> subst p <;> norm_num
  · rw [hfac]
    decide

private theorem data_2465 :
    ¬ Nat.Prime 2465 ∧ Squarefree 2465 ∧
    (∀ p ∈ (2465 : ℕ).primeFactors, (p - 1) ∣ (2465 - 1)) ∧ (2465 : ℕ).primeFactors.card = 3 := by
  have hp5 : Nat.Prime 5 := by norm_num
  have hp17 : Nat.Prime 17 := by norm_num
  have hp29 : Nat.Prime 29 := by norm_num
  have hfac : (2465 : ℕ).primeFactors = {5, 17, 29} := by
    rw [show (2465 : ℕ) = 5 * 17 * 29 by rfl]
    repeat rw [Nat.primeFactors_mul (by norm_num) (by norm_num)]
    ext p
    simp [hp5.primeFactors, hp17.primeFactors, hp29.primeFactors, or_assoc]
  refine ⟨by norm_num, ?_, ?_, ?_⟩
  · rw [show (2465 : ℕ) = 5 * 17 * 29 by rfl]
    simp only [Nat.squarefree_mul_iff, hp5.squarefree, hp17.squarefree, hp29.squarefree, true_and, and_true]
    decide
  · intro p hp
    rw [hfac] at hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with h | h | h <;> subst p <;> norm_num
  · rw [hfac]
    decide

private theorem data_2821 :
    ¬ Nat.Prime 2821 ∧ Squarefree 2821 ∧
    (∀ p ∈ (2821 : ℕ).primeFactors, (p - 1) ∣ (2821 - 1)) ∧ (2821 : ℕ).primeFactors.card = 3 := by
  have hp7 : Nat.Prime 7 := by norm_num
  have hp13 : Nat.Prime 13 := by norm_num
  have hp31 : Nat.Prime 31 := by norm_num
  have hfac : (2821 : ℕ).primeFactors = {7, 13, 31} := by
    rw [show (2821 : ℕ) = 7 * 13 * 31 by rfl]
    repeat rw [Nat.primeFactors_mul (by norm_num) (by norm_num)]
    ext p
    simp [hp7.primeFactors, hp13.primeFactors, hp31.primeFactors, or_assoc]
  refine ⟨by norm_num, ?_, ?_, ?_⟩
  · rw [show (2821 : ℕ) = 7 * 13 * 31 by rfl]
    simp only [Nat.squarefree_mul_iff, hp7.squarefree, hp13.squarefree, hp31.squarefree, true_and, and_true]
    decide
  · intro p hp
    rw [hfac] at hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with h | h | h <;> subst p <;> norm_num
  · rw [hfac]
    decide

private theorem data_6601 :
    ¬ Nat.Prime 6601 ∧ Squarefree 6601 ∧
    (∀ p ∈ (6601 : ℕ).primeFactors, (p - 1) ∣ (6601 - 1)) ∧ (6601 : ℕ).primeFactors.card = 3 := by
  have hp7 : Nat.Prime 7 := by norm_num
  have hp23 : Nat.Prime 23 := by norm_num
  have hp41 : Nat.Prime 41 := by norm_num
  have hfac : (6601 : ℕ).primeFactors = {7, 23, 41} := by
    rw [show (6601 : ℕ) = 7 * 23 * 41 by rfl]
    repeat rw [Nat.primeFactors_mul (by norm_num) (by norm_num)]
    ext p
    simp [hp7.primeFactors, hp23.primeFactors, hp41.primeFactors, or_assoc]
  refine ⟨by norm_num, ?_, ?_, ?_⟩
  · rw [show (6601 : ℕ) = 7 * 23 * 41 by rfl]
    simp only [Nat.squarefree_mul_iff, hp7.squarefree, hp23.squarefree, hp41.squarefree, true_and, and_true]
    decide
  · intro p hp
    rw [hfac] at hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with h | h | h <;> subst p <;> norm_num
  · rw [hfac]
    decide

private theorem data_8911 :
    ¬ Nat.Prime 8911 ∧ Squarefree 8911 ∧
    (∀ p ∈ (8911 : ℕ).primeFactors, (p - 1) ∣ (8911 - 1)) ∧ (8911 : ℕ).primeFactors.card = 3 := by
  have hp7 : Nat.Prime 7 := by norm_num
  have hp19 : Nat.Prime 19 := by norm_num
  have hp67 : Nat.Prime 67 := by norm_num
  have hfac : (8911 : ℕ).primeFactors = {7, 19, 67} := by
    rw [show (8911 : ℕ) = 7 * 19 * 67 by rfl]
    repeat rw [Nat.primeFactors_mul (by norm_num) (by norm_num)]
    ext p
    simp [hp7.primeFactors, hp19.primeFactors, hp67.primeFactors, or_assoc]
  refine ⟨by norm_num, ?_, ?_, ?_⟩
  · rw [show (8911 : ℕ) = 7 * 19 * 67 by rfl]
    simp only [Nat.squarefree_mul_iff, hp7.squarefree, hp19.squarefree, hp67.squarefree, true_and, and_true]
    decide
  · intro p hp
    rw [hfac] at hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with h | h | h <;> subst p <;> norm_num
  · rw [hfac]
    decide

private theorem data_10585 :
    ¬ Nat.Prime 10585 ∧ Squarefree 10585 ∧
    (∀ p ∈ (10585 : ℕ).primeFactors, (p - 1) ∣ (10585 - 1)) ∧ (10585 : ℕ).primeFactors.card = 3 := by
  have hp5 : Nat.Prime 5 := by norm_num
  have hp29 : Nat.Prime 29 := by norm_num
  have hp73 : Nat.Prime 73 := by norm_num
  have hfac : (10585 : ℕ).primeFactors = {5, 29, 73} := by
    rw [show (10585 : ℕ) = 5 * 29 * 73 by rfl]
    repeat rw [Nat.primeFactors_mul (by norm_num) (by norm_num)]
    ext p
    simp [hp5.primeFactors, hp29.primeFactors, hp73.primeFactors, or_assoc]
  refine ⟨by norm_num, ?_, ?_, ?_⟩
  · rw [show (10585 : ℕ) = 5 * 29 * 73 by rfl]
    simp only [Nat.squarefree_mul_iff, hp5.squarefree, hp29.squarefree, hp73.squarefree, true_and, and_true]
    decide
  · intro p hp
    rw [hfac] at hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with h | h | h <;> subst p <;> norm_num
  · rw [hfac]
    decide

private theorem data_15841 :
    ¬ Nat.Prime 15841 ∧ Squarefree 15841 ∧
    (∀ p ∈ (15841 : ℕ).primeFactors, (p - 1) ∣ (15841 - 1)) ∧ (15841 : ℕ).primeFactors.card = 3 := by
  have hp7 : Nat.Prime 7 := by norm_num
  have hp31 : Nat.Prime 31 := by norm_num
  have hp73 : Nat.Prime 73 := by norm_num
  have hfac : (15841 : ℕ).primeFactors = {7, 31, 73} := by
    rw [show (15841 : ℕ) = 7 * 31 * 73 by rfl]
    repeat rw [Nat.primeFactors_mul (by norm_num) (by norm_num)]
    ext p
    simp [hp7.primeFactors, hp31.primeFactors, hp73.primeFactors, or_assoc]
  refine ⟨by norm_num, ?_, ?_, ?_⟩
  · rw [show (15841 : ℕ) = 7 * 31 * 73 by rfl]
    simp only [Nat.squarefree_mul_iff, hp7.squarefree, hp31.squarefree, hp73.squarefree, true_and, and_true]
    decide
  · intro p hp
    rw [hfac] at hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with h | h | h <;> subst p <;> norm_num
  · rw [hfac]
    decide

private theorem data_29341 :
    ¬ Nat.Prime 29341 ∧ Squarefree 29341 ∧
    (∀ p ∈ (29341 : ℕ).primeFactors, (p - 1) ∣ (29341 - 1)) ∧ (29341 : ℕ).primeFactors.card = 3 := by
  have hp13 : Nat.Prime 13 := by norm_num
  have hp37 : Nat.Prime 37 := by norm_num
  have hp61 : Nat.Prime 61 := by norm_num
  have hfac : (29341 : ℕ).primeFactors = {13, 37, 61} := by
    rw [show (29341 : ℕ) = 13 * 37 * 61 by rfl]
    repeat rw [Nat.primeFactors_mul (by norm_num) (by norm_num)]
    ext p
    simp [hp13.primeFactors, hp37.primeFactors, hp61.primeFactors, or_assoc]
  refine ⟨by norm_num, ?_, ?_, ?_⟩
  · rw [show (29341 : ℕ) = 13 * 37 * 61 by rfl]
    simp only [Nat.squarefree_mul_iff, hp13.squarefree, hp37.squarefree, hp61.squarefree, true_and, and_true]
    decide
  · intro p hp
    rw [hfac] at hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with h | h | h <;> subst p <;> norm_num
  · rw [hfac]
    decide

private theorem data_46657 :
    ¬ Nat.Prime 46657 ∧ Squarefree 46657 ∧
    (∀ p ∈ (46657 : ℕ).primeFactors, (p - 1) ∣ (46657 - 1)) ∧ (46657 : ℕ).primeFactors.card = 3 := by
  have hp13 : Nat.Prime 13 := by norm_num
  have hp37 : Nat.Prime 37 := by norm_num
  have hp97 : Nat.Prime 97 := by norm_num
  have hfac : (46657 : ℕ).primeFactors = {13, 37, 97} := by
    rw [show (46657 : ℕ) = 13 * 37 * 97 by rfl]
    repeat rw [Nat.primeFactors_mul (by norm_num) (by norm_num)]
    ext p
    simp [hp13.primeFactors, hp37.primeFactors, hp97.primeFactors, or_assoc]
  refine ⟨by norm_num, ?_, ?_, ?_⟩
  · rw [show (46657 : ℕ) = 13 * 37 * 97 by rfl]
    simp only [Nat.squarefree_mul_iff, hp13.squarefree, hp37.squarefree, hp97.squarefree, true_and, and_true]
    decide
  · intro p hp
    rw [hfac] at hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with h | h | h <;> subst p <;> norm_num
  · rw [hfac]
    decide

private theorem data_52633 :
    ¬ Nat.Prime 52633 ∧ Squarefree 52633 ∧
    (∀ p ∈ (52633 : ℕ).primeFactors, (p - 1) ∣ (52633 - 1)) ∧ (52633 : ℕ).primeFactors.card = 3 := by
  have hp7 : Nat.Prime 7 := by norm_num
  have hp73 : Nat.Prime 73 := by norm_num
  have hp103 : Nat.Prime 103 := by norm_num
  have hfac : (52633 : ℕ).primeFactors = {7, 73, 103} := by
    rw [show (52633 : ℕ) = 7 * 73 * 103 by rfl]
    repeat rw [Nat.primeFactors_mul (by norm_num) (by norm_num)]
    ext p
    simp [hp7.primeFactors, hp73.primeFactors, hp103.primeFactors, or_assoc]
  refine ⟨by norm_num, ?_, ?_, ?_⟩
  · rw [show (52633 : ℕ) = 7 * 73 * 103 by rfl]
    simp only [Nat.squarefree_mul_iff, hp7.squarefree, hp73.squarefree, hp103.squarefree, true_and, and_true]
    decide
  · intro p hp
    rw [hfac] at hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with h | h | h <;> subst p <;> norm_num
  · rw [hfac]
    decide

theorem target_bound : target_pred 12 := by
  let T : Finset ℕ := {561, 1105, 1729, 2465, 2821, 6601, 8911, 10585, 15841, 29341, 46657, 52633}
  have hc : T.card = 12 := by decide
  have hsub : T ⊆ (Finset.Icc 3 100000).filter (fun n => ¬ Nat.Prime n ∧ Squarefree n ∧ (((Finset.Icc 2 n).filter (fun p => Nat.Prime p ∧ p ∣ n)).card) = 3 ∧ ∀ p ∈ (Finset.Icc 2 n).filter Nat.Prime, p ∣ n → (p - 1) ∣ (n - 1)) := by
    intro n hn
    rw [Finset.mem_filter]
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by norm_num, data_561.1, data_561.2.1, by rw [factors_as_interval (by norm_num)]; exact data_561.2.2.2, (fun p hP hdiv => data_561.2.2.1 p (factor_dvd (Finset.mem_filter.mp hP).2 hdiv (by norm_num)))⟩
    · exact ⟨by norm_num, data_1105.1, data_1105.2.1, by rw [factors_as_interval (by norm_num)]; exact data_1105.2.2.2, (fun p hP hdiv => data_1105.2.2.1 p (factor_dvd (Finset.mem_filter.mp hP).2 hdiv (by norm_num)))⟩
    · exact ⟨by norm_num, data_1729.1, data_1729.2.1, by rw [factors_as_interval (by norm_num)]; exact data_1729.2.2.2, (fun p hP hdiv => data_1729.2.2.1 p (factor_dvd (Finset.mem_filter.mp hP).2 hdiv (by norm_num)))⟩
    · exact ⟨by norm_num, data_2465.1, data_2465.2.1, by rw [factors_as_interval (by norm_num)]; exact data_2465.2.2.2, (fun p hP hdiv => data_2465.2.2.1 p (factor_dvd (Finset.mem_filter.mp hP).2 hdiv (by norm_num)))⟩
    · exact ⟨by norm_num, data_2821.1, data_2821.2.1, by rw [factors_as_interval (by norm_num)]; exact data_2821.2.2.2, (fun p hP hdiv => data_2821.2.2.1 p (factor_dvd (Finset.mem_filter.mp hP).2 hdiv (by norm_num)))⟩
    · exact ⟨by norm_num, data_6601.1, data_6601.2.1, by rw [factors_as_interval (by norm_num)]; exact data_6601.2.2.2, (fun p hP hdiv => data_6601.2.2.1 p (factor_dvd (Finset.mem_filter.mp hP).2 hdiv (by norm_num)))⟩
    · exact ⟨by norm_num, data_8911.1, data_8911.2.1, by rw [factors_as_interval (by norm_num)]; exact data_8911.2.2.2, (fun p hP hdiv => data_8911.2.2.1 p (factor_dvd (Finset.mem_filter.mp hP).2 hdiv (by norm_num)))⟩
    · exact ⟨by norm_num, data_10585.1, data_10585.2.1, by rw [factors_as_interval (by norm_num)]; exact data_10585.2.2.2, (fun p hP hdiv => data_10585.2.2.1 p (factor_dvd (Finset.mem_filter.mp hP).2 hdiv (by norm_num)))⟩
    · exact ⟨by norm_num, data_15841.1, data_15841.2.1, by rw [factors_as_interval (by norm_num)]; exact data_15841.2.2.2, (fun p hP hdiv => data_15841.2.2.1 p (factor_dvd (Finset.mem_filter.mp hP).2 hdiv (by norm_num)))⟩
    · exact ⟨by norm_num, data_29341.1, data_29341.2.1, by rw [factors_as_interval (by norm_num)]; exact data_29341.2.2.2, (fun p hP hdiv => data_29341.2.2.1 p (factor_dvd (Finset.mem_filter.mp hP).2 hdiv (by norm_num)))⟩
    · exact ⟨by norm_num, data_46657.1, data_46657.2.1, by rw [factors_as_interval (by norm_num)]; exact data_46657.2.2.2, (fun p hP hdiv => data_46657.2.2.1 p (factor_dvd (Finset.mem_filter.mp hP).2 hdiv (by norm_num)))⟩
    · exact ⟨by norm_num, data_52633.1, data_52633.2.1, by rw [factors_as_interval (by norm_num)]; exact data_52633.2.2.2, (fun p hP hdiv => data_52633.2.2.1 p (factor_dvd (Finset.mem_filter.mp hP).2 hdiv (by norm_num)))⟩
  have hcard := Finset.card_le_card hsub
  rw [hc] at hcard
  unfold target_pred
  exact_mod_cast hcard
end SharpBounds

#print axioms SharpBounds.target_bound
