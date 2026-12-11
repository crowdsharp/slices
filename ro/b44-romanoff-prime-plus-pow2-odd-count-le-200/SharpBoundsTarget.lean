module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime

@[expose] public section

open Classical

private def certifiedRepresentation (n : ℕ) : Prop := ∃ k ∈ Finset.Icc 1 8, 2 ^ k + 2 ≤ 2 * n + 1 ∧ Nat.Prime (2 * n + 1 - 2 ^ k)

private theorem cardCombine (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) :
    ((Finset.Ico a c).filter certifiedRepresentation).card =
      ((Finset.Ico a b).filter certifiedRepresentation).card + ((Finset.Ico b c).filter certifiedRepresentation).card := by
  rw [← Finset.Ico_union_Ico_eq_Ico hab hbc, Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive a b c))]


set_option maxHeartbeats 400000 in
private theorem counted1 : 35 ≤ ((Finset.Ico 1 37).filter certifiedRepresentation).card := by
  let s : Finset ℕ := {2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36}
  have hs : s ⊆ (Finset.Ico 1 37).filter certifiedRepresentation := by
    intro n hn
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Ico], ?_⟩ <;>
      unfold certifiedRepresentation
    · exact ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩
    · exact ⟨2, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩
    · exact ⟨2, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩
    · exact ⟨2, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩
    · exact ⟨2, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩
    · exact ⟨4, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩
    · exact ⟨2, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩
    · exact ⟨2, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩
    · exact ⟨2, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩
    · exact ⟨2, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩
    · exact ⟨4, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩
    · exact ⟨2, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩
    · exact ⟨4, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩
    · exact ⟨2, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩
    · exact ⟨2, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩
  have he : s.card = 35 := by decide
  rw [← he]
  exact Finset.card_le_card hs

set_option maxHeartbeats 400000 in
private theorem counted37 : 35 ≤ ((Finset.Ico 37 73).filter certifiedRepresentation).card := by
  let s : Finset ℕ := {37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72}
  have hs : s ⊆ (Finset.Ico 37 73).filter certifiedRepresentation := by
    intro n hn
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Ico], ?_⟩ <;>
      unfold certifiedRepresentation
    · exact ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩
    · exact ⟨2, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩
    · exact ⟨2, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩
    · exact ⟨2, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩
    · exact ⟨4, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩
    · exact ⟨2, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩
    · exact ⟨4, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩
    · exact ⟨2, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩
    · exact ⟨2, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩
    · exact ⟨2, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩
    · exact ⟨2, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩
    · exact ⟨4, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩
    · exact ⟨4, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩
    · exact ⟨4, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩
    · exact ⟨2, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩
    · exact ⟨2, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩
    · exact ⟨6, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩
    · exact ⟨2, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩
  have he : s.card = 35 := by decide
  rw [← he]
  exact Finset.card_le_card hs

set_option maxHeartbeats 400000 in
private theorem counted73 : 26 ≤ ((Finset.Ico 73 100).filter certifiedRepresentation).card := by
  let s : Finset ℕ := {73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99}
  have hs : s ⊆ (Finset.Ico 73 100).filter certifiedRepresentation := by
    intro n hn
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Ico], ?_⟩ <;>
      unfold certifiedRepresentation
    · exact ⟨3, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩
    · exact ⟨2, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩
    · exact ⟨2, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩
    · exact ⟨2, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩
    · exact ⟨2, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩
    · exact ⟨4, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩
    · exact ⟨2, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩
    · exact ⟨4, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩
    · exact ⟨2, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩
    · exact ⟨6, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩
    · exact ⟨2, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩
  have he : s.card = 26 := by decide
  rw [← he]
  exact Finset.card_le_card hs

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ro/b44-romanoff-prime-plus-pow2-odd-count-le-200/ (exclude .lake/) -/


open Classical

namespace SharpBounds

/-- Romanoff Representation Count #{3 ≤ n ≤ 199 Odd : ∃ k ≥ 1, p Prime, n = p + 2^k} ≥ C (96 of 99) (`|{1 <= m <= 99 : exists 1 <= k <= 8, exists p prime, 2*m + 1 = p + 2^k}| >= C  (90 -> sharp 96)`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ ((((Finset.Icc 1 99).filter (fun m => ∃ k ∈ Finset.Icc 1 8, 2 ^ k + 2 ≤ 2 * m + 1 ∧ Nat.Prime (2 * m + 1 - 2 ^ k))).card : ℕ) : ℝ)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem target_bound : target_pred (96) := by
  unfold target_pred
  have hc : 96 ≤ ((Finset.Icc 1 99).filter certifiedRepresentation).card := by
    rw [← Finset.Ico_add_one_right_eq_Icc, show (99:ℕ) + 1 = 100 by rfl]
    rw [cardCombine 1 37 100 (by norm_num) (by norm_num)]
    rw [cardCombine 37 73 100 (by norm_num) (by norm_num)]
    have bound1 := counted1
    have bound37 := counted37
    have bound73 := counted73
    omega
  have he : (Finset.Icc 1 99).filter (fun n => ∃ k ∈ Finset.Icc 1 8, 2 ^ k + 2 ≤ 2 * n + 1 ∧ Nat.Prime (2 * n + 1 - 2 ^ k)) =
    (Finset.Icc 1 99).filter certifiedRepresentation := by
    apply Finset.filter_congr
    intro n _
    rfl
  rw [he]
  exact_mod_cast hc

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
