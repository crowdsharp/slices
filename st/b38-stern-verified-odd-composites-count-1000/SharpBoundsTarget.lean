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

private def certifiedRepresentation (n : ℕ) : Prop := n % 2 = 1 ∧ ¬ Nat.Prime n ∧ ∃ b ∈ Finset.Icc 1 23, 2 * b ^ 2 < n ∧ Nat.Prime (n - 2 * b ^ 2)

private theorem cardCombine (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) :
    ((Finset.Ico a c).filter certifiedRepresentation).card =
      ((Finset.Ico a b).filter certifiedRepresentation).card + ((Finset.Ico b c).filter certifiedRepresentation).card := by
  rw [← Finset.Ico_union_Ico_eq_Ico hab hbc, Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive a b c))]


set_option maxHeartbeats 400000 in
private theorem counted9 : 8 ≤ ((Finset.Ico 9 45).filter certifiedRepresentation).card := by
  let s : Finset ℕ := {9, 15, 21, 25, 27, 33, 35, 39}
  have hs : s ⊆ (Finset.Ico 9 45).filter certifiedRepresentation := by
    intro n hn
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Ico], ?_⟩ <;>
      unfold certifiedRepresentation
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨2, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨3, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
  have he : s.card = 8 := by decide
  rw [← he]
  exact Finset.card_le_card hs

set_option maxHeartbeats 400000 in
private theorem counted45 : 10 ≤ ((Finset.Ico 45 81).filter certifiedRepresentation).card := by
  let s : Finset ℕ := {45, 49, 51, 55, 57, 63, 65, 69, 75, 77}
  have hs : s ⊆ (Finset.Ico 45 81).filter certifiedRepresentation := by
    intro n hn
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Ico], ?_⟩ <;>
      unfold certifiedRepresentation
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨2, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨5, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨3, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨3, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
  have he : s.card = 10 := by decide
  rw [← he]
  exact Finset.card_le_card hs

set_option maxHeartbeats 400000 in
private theorem counted81 : 10 ≤ ((Finset.Ico 81 117).filter certifiedRepresentation).card := by
  let s : Finset ℕ := {81, 85, 87, 91, 93, 95, 99, 105, 111, 115}
  have hs : s ⊆ (Finset.Ico 81 117).filter certifiedRepresentation := by
    intro n hn
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Ico], ?_⟩ <;>
      unfold certifiedRepresentation
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨2, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨4, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨6, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
  have he : s.card = 10 := by decide
  rw [← he]
  exact Finset.card_le_card hs

set_option maxHeartbeats 400000 in
private theorem counted117 : 12 ≤ ((Finset.Ico 117 153).filter certifiedRepresentation).card := by
  let s : Finset ℕ := {117, 119, 121, 123, 125, 129, 133, 135, 141, 143, 145, 147}
  have hs : s ⊆ (Finset.Ico 117 153).filter certifiedRepresentation := by
    intro n hn
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Ico], ?_⟩ <;>
      unfold certifiedRepresentation
    · exact ⟨by norm_num, by norm_num, ⟨2, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨3, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨2, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨5, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨3, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨2, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨6, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨2, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨2, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
  have he : s.card = 12 := by decide
  rw [← he]
  exact Finset.card_le_card hs

set_option maxHeartbeats 400000 in
private theorem counted153 : 12 ≤ ((Finset.Ico 153 189).filter certifiedRepresentation).card := by
  let s : Finset ℕ := {153, 155, 159, 161, 165, 169, 171, 175, 177, 183, 185, 187}
  have hs : s ⊆ (Finset.Ico 153 189).filter certifiedRepresentation := by
    intro n hn
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Ico], ?_⟩ <;>
      unfold certifiedRepresentation
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨3, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨6, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨2, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨5, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨3, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨2, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
  have he : s.card = 12 := by decide
  rw [← he]
  exact Finset.card_le_card hs

set_option maxHeartbeats 400000 in
private theorem counted189 : 12 ≤ ((Finset.Ico 189 225).filter certifiedRepresentation).card := by
  let s : Finset ℕ := {189, 195, 201, 203, 205, 207, 209, 213, 215, 217, 219, 221}
  have hs : s ⊆ (Finset.Ico 189 225).filter certifiedRepresentation := by
    intro n hn
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Ico], ?_⟩ <;>
      unfold certifiedRepresentation
    · exact ⟨by norm_num, by norm_num, ⟨2, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨6, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨2, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨2, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨3, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨3, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨3, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨2, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨6, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
  have he : s.card = 12 := by decide
  rw [← he]
  exact Finset.card_le_card hs

set_option maxHeartbeats 400000 in
private theorem counted225 : 11 ≤ ((Finset.Ico 225 261).filter certifiedRepresentation).card := by
  let s : Finset ℕ := {225, 231, 235, 237, 243, 245, 247, 249, 253, 255, 259}
  have hs : s ⊆ (Finset.Ico 225 261).filter certifiedRepresentation := by
    intro n hn
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Ico], ?_⟩ <;>
      unfold certifiedRepresentation
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨2, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨3, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨2, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨2, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨4, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
  have he : s.card = 11 := by decide
  rw [← he]
  exact Finset.card_le_card hs

set_option maxHeartbeats 400000 in
private theorem counted261 : 11 ≤ ((Finset.Ico 261 297).filter certifiedRepresentation).card := by
  let s : Finset ℕ := {261, 265, 267, 273, 275, 279, 285, 287, 289, 291, 295}
  have hs : s ⊆ (Finset.Ico 261 297).filter certifiedRepresentation := by
    intro n hn
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Ico], ?_⟩ <;>
      unfold certifiedRepresentation
    · exact ⟨by norm_num, by norm_num, ⟨4, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨8, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨3, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨3, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨2, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨2, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
  have he : s.card = 11 := by decide
  rw [← he]
  exact Finset.card_le_card hs

set_option maxHeartbeats 400000 in
private theorem counted297 : 13 ≤ ((Finset.Ico 297 333).filter certifiedRepresentation).card := by
  let s : Finset ℕ := {297, 299, 301, 303, 305, 309, 315, 319, 321, 323, 325, 327, 329}
  have hs : s ⊆ (Finset.Ico 297 333).filter certifiedRepresentation := by
    intro n hn
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Ico], ?_⟩ <;>
      unfold certifiedRepresentation
    · exact ⟨by norm_num, by norm_num, ⟨7, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨3, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨2, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨4, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨6, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨2, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨6, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨2, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨5, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨3, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
  have he : s.card = 13 := by decide
  rw [← he]
  exact Finset.card_le_card hs

set_option maxHeartbeats 400000 in
private theorem counted333 : 12 ≤ ((Finset.Ico 333 369).filter certifiedRepresentation).card := by
  let s : Finset ℕ := {333, 335, 339, 341, 343, 345, 351, 355, 357, 361, 363, 365}
  have hs : s ⊆ (Finset.Ico 333 369).filter certifiedRepresentation := by
    intro n hn
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Ico], ?_⟩ <;>
      unfold certifiedRepresentation
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨3, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨6, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨4, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨2, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨2, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨4, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨3, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
  have he : s.card = 12 := by decide
  rw [← he]
  exact Finset.card_le_card hs

set_option maxHeartbeats 400000 in
private theorem counted369 : 12 ≤ ((Finset.Ico 369 405).filter certifiedRepresentation).card := by
  let s : Finset ℕ := {369, 371, 375, 377, 381, 385, 387, 391, 393, 395, 399, 403}
  have hs : s ⊆ (Finset.Ico 369 405).filter certifiedRepresentation := by
    intro n hn
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Ico], ?_⟩ <;>
      unfold certifiedRepresentation
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨3, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨3, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨2, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨10, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨9, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
  have he : s.card = 12 := by decide
  rw [← he]
  exact Finset.card_le_card hs

set_option maxHeartbeats 400000 in
private theorem counted405 : 12 ≤ ((Finset.Ico 405 441).filter certifiedRepresentation).card := by
  let s : Finset ℕ := {405, 407, 411, 413, 415, 417, 423, 425, 427, 429, 435, 437}
  have hs : s ⊆ (Finset.Ico 405 441).filter certifiedRepresentation := by
    intro n hn
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Ico], ?_⟩ <;>
      unfold certifiedRepresentation
    · exact ⟨by norm_num, by norm_num, ⟨2, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨3, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨9, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨3, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨2, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨6, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨2, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨2, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨3, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
  have he : s.card = 12 := by decide
  rw [← he]
  exact Finset.card_le_card hs

set_option maxHeartbeats 400000 in
private theorem counted441 : 12 ≤ ((Finset.Ico 441 477).filter certifiedRepresentation).card := by
  let s : Finset ℕ := {441, 445, 447, 451, 453, 455, 459, 465, 469, 471, 473, 475}
  have hs : s ⊆ (Finset.Ico 441 477).filter certifiedRepresentation := by
    intro n hn
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Ico], ?_⟩ <;>
      unfold certifiedRepresentation
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨2, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨4, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨6, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨2, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨6, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨2, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
  have he : s.card = 12 := by decide
  rw [← he]
  exact Finset.card_le_card hs

set_option maxHeartbeats 400000 in
private theorem counted477 : 12 ≤ ((Finset.Ico 477 513).filter certifiedRepresentation).card := by
  let s : Finset ℕ := {477, 481, 483, 485, 489, 493, 495, 497, 501, 505, 507, 511}
  have hs : s ⊆ (Finset.Ico 477 513).filter certifiedRepresentation := by
    intro n hn
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Ico], ?_⟩ <;>
      unfold certifiedRepresentation
    · exact ⟨by norm_num, by norm_num, ⟨7, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨5, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨3, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨2, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨3, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨2, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
  have he : s.card = 12 := by decide
  rw [← he]
  exact Finset.card_le_card hs

set_option maxHeartbeats 400000 in
private theorem counted513 : 14 ≤ ((Finset.Ico 513 549).filter certifiedRepresentation).card := by
  let s : Finset ℕ := {513, 515, 517, 519, 525, 527, 529, 531, 533, 535, 537, 539, 543, 545}
  have hs : s ⊆ (Finset.Ico 513 549).filter certifiedRepresentation := by
    intro n hn
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Ico], ?_⟩ <;>
      unfold certifiedRepresentation
    · exact ⟨by norm_num, by norm_num, ⟨5, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨6, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨2, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨4, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨3, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨2, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨2, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨6, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨4, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨5, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨3, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨9, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
  have he : s.card = 14 := by decide
  rw [← he]
  exact Finset.card_le_card hs

set_option maxHeartbeats 400000 in
private theorem counted549 : 13 ≤ ((Finset.Ico 549 585).filter certifiedRepresentation).card := by
  let s : Finset ℕ := {549, 551, 553, 555, 559, 561, 565, 567, 573, 575, 579, 581, 583}
  have hs : s ⊆ (Finset.Ico 549 585).filter certifiedRepresentation := by
    intro n hn
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Ico], ?_⟩ <;>
      unfold certifiedRepresentation
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨6, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨4, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨2, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨7, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨8, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨3, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨3, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨9, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
  have he : s.card = 13 := by decide
  rw [← he]
  exact Finset.card_le_card hs

set_option maxHeartbeats 400000 in
private theorem counted585 : 10 ≤ ((Finset.Ico 585 621).filter certifiedRepresentation).card := by
  let s : Finset ℕ := {585, 589, 591, 595, 597, 603, 605, 609, 611, 615}
  have hs : s ⊆ (Finset.Ico 585 621).filter certifiedRepresentation := by
    intro n hn
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Ico], ?_⟩ <;>
      unfold certifiedRepresentation
    · exact ⟨by norm_num, by norm_num, ⟨2, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨5, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨5, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨3, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨3, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
  have he : s.card = 10 := by decide
  rw [← he]
  exact Finset.card_le_card hs

set_option maxHeartbeats 400000 in
private theorem counted621 : 13 ≤ ((Finset.Ico 621 657).filter certifiedRepresentation).card := by
  let s : Finset ℕ := {621, 623, 625, 627, 629, 633, 635, 637, 639, 645, 649, 651, 655}
  have hs : s ⊆ (Finset.Ico 621 657).filter certifiedRepresentation := by
    intro n hn
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Ico], ?_⟩ <;>
      unfold certifiedRepresentation
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨9, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨2, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨2, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨6, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨3, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨3, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨2, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨2, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
  have he : s.card = 13 := by decide
  rw [← he]
  exact Finset.card_le_card hs

set_option maxHeartbeats 400000 in
private theorem counted657 : 12 ≤ ((Finset.Ico 657 693).filter certifiedRepresentation).card := by
  let s : Finset ℕ := {657, 663, 665, 667, 669, 671, 675, 679, 681, 685, 687, 689}
  have hs : s ⊆ (Finset.Ico 657 693).filter certifiedRepresentation := by
    intro n hn
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Ico], ?_⟩ <;>
      unfold certifiedRepresentation
    · exact ⟨by norm_num, by norm_num, ⟨5, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨3, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨2, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨2, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨3, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨2, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨10, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨6, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
  have he : s.card = 12 := by decide
  rw [← he]
  exact Finset.card_le_card hs

set_option maxHeartbeats 400000 in
private theorem counted693 : 14 ≤ ((Finset.Ico 693 729).filter certifiedRepresentation).card := by
  let s : Finset ℕ := {693, 695, 697, 699, 703, 705, 707, 711, 713, 715, 717, 721, 723, 725}
  have hs : s ⊆ (Finset.Ico 693 729).filter certifiedRepresentation := by
    intro n hn
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Ico], ?_⟩ <;>
      unfold certifiedRepresentation
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨3, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨5, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨2, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨4, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨12, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨6, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨4, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨2, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨4, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨6, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
  have he : s.card = 14 := by decide
  rw [← he]
  exact Finset.card_le_card hs

set_option maxHeartbeats 400000 in
private theorem counted729 : 12 ≤ ((Finset.Ico 729 765).filter certifiedRepresentation).card := by
  let s : Finset ℕ := {729, 731, 735, 737, 741, 745, 747, 749, 753, 755, 759, 763}
  have hs : s ⊆ (Finset.Ico 729 765).filter certifiedRepresentation := by
    intro n hn
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Ico], ?_⟩ <;>
      unfold certifiedRepresentation
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨6, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨3, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨2, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨6, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨6, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
  have he : s.card = 12 := by decide
  rw [← he]
  exact Finset.card_le_card hs

set_option maxHeartbeats 400000 in
private theorem counted765 : 14 ≤ ((Finset.Ico 765 801).filter certifiedRepresentation).card := by
  let s : Finset ℕ := {765, 767, 771, 775, 777, 779, 781, 783, 785, 789, 791, 793, 795, 799}
  have hs : s ⊆ (Finset.Ico 765 801).filter certifiedRepresentation := by
    intro n hn
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Ico], ?_⟩ <;>
      unfold certifiedRepresentation
    · exact ⟨by norm_num, by norm_num, ⟨2, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨12, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨2, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨3, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨2, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨4, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨18, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨3, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨4, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨2, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
  have he : s.card = 14 := by decide
  rw [← he]
  exact Finset.card_le_card hs

set_option maxHeartbeats 400000 in
private theorem counted801 : 12 ≤ ((Finset.Ico 801 837).filter certifiedRepresentation).card := by
  let s : Finset ℕ := {801, 803, 805, 807, 813, 815, 817, 819, 825, 831, 833, 835}
  have hs : s ⊆ (Finset.Ico 801 837).filter certifiedRepresentation := by
    intro n hn
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Ico], ?_⟩ <;>
      unfold certifiedRepresentation
    · exact ⟨by norm_num, by norm_num, ⟨4, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨9, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨2, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨5, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨3, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨2, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨2, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨6, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨2, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
  have he : s.card = 12 := by decide
  rw [← he]
  exact Finset.card_le_card hs

set_option maxHeartbeats 400000 in
private theorem counted837 : 13 ≤ ((Finset.Ico 837 873).filter certifiedRepresentation).card := by
  let s : Finset ℕ := {837, 841, 843, 845, 847, 849, 851, 855, 861, 865, 867, 869, 871}
  have hs : s ⊆ (Finset.Ico 837 873).filter certifiedRepresentation := by
    intro n hn
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Ico], ?_⟩ <;>
      unfold certifiedRepresentation
    · exact ⟨by norm_num, by norm_num, ⟨2, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨4, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨3, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨2, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨7, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨12, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨2, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨6, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨2, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
  have he : s.card = 13 := by decide
  rw [← he]
  exact Finset.card_le_card hs

set_option maxHeartbeats 400000 in
private theorem counted873 : 13 ≤ ((Finset.Ico 873 909).filter certifiedRepresentation).card := by
  let s : Finset ℕ := {873, 875, 879, 885, 889, 891, 893, 895, 897, 899, 901, 903, 905}
  have hs : s ⊆ (Finset.Ico 873 909).filter certifiedRepresentation := by
    intro n hn
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Ico], ?_⟩ <;>
      unfold certifiedRepresentation
    · exact ⟨by norm_num, by norm_num, ⟨5, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨3, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨2, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨6, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨2, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨8, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨3, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨3, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨5, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨3, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
  have he : s.card = 13 := by decide
  rw [← he]
  exact Finset.card_le_card hs

set_option maxHeartbeats 400000 in
private theorem counted909 : 13 ≤ ((Finset.Ico 909 945).filter certifiedRepresentation).card := by
  let s : Finset ℕ := {909, 913, 915, 917, 921, 923, 925, 927, 931, 933, 935, 939, 943}
  have hs : s ⊆ (Finset.Ico 909 945).filter certifiedRepresentation := by
    intro n hn
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Ico], ?_⟩ <;>
      unfold certifiedRepresentation
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨2, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨15, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨9, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨3, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨2, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨5, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨6, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
  have he : s.card = 13 := by decide
  rw [← he]
  exact Finset.card_le_card hs

set_option maxHeartbeats 400000 in
private theorem counted945 : 13 ≤ ((Finset.Ico 945 981).filter certifiedRepresentation).card := by
  let s : Finset ℕ := {945, 949, 951, 955, 957, 959, 961, 963, 965, 969, 973, 975, 979}
  have hs : s ⊆ (Finset.Ico 945 981).filter certifiedRepresentation := by
    intro n hn
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Ico], ?_⟩ <;>
      unfold certifiedRepresentation
    · exact ⟨by norm_num, by norm_num, ⟨2, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨4, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨5, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨3, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨2, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨14, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨3, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨2, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
  have he : s.card = 13 := by decide
  rw [← he]
  exact Finset.card_le_card hs

set_option maxHeartbeats 400000 in
private theorem counted981 : 7 ≤ ((Finset.Ico 981 1001).filter certifiedRepresentation).card := by
  let s : Finset ℕ := {981, 985, 987, 989, 993, 995, 999}
  have hs : s ⊆ (Finset.Ico 981 1001).filter certifiedRepresentation := by
    intro n hn
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Ico], ?_⟩ <;>
      unfold certifiedRepresentation
    · exact ⟨by norm_num, by norm_num, ⟨7, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨5, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨3, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨3, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1, by norm_num [Finset.mem_Icc], by norm_num, by norm_num⟩⟩
  have he : s.card = 7 := by decide
  rw [← he]
  exact Finset.card_le_card hs

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/st/b38-stern-verified-odd-composites-count-1000/ (exclude .lake/) -/


open Classical

namespace SharpBounds

/-- Count of Odd Composites n ∈ [9, 1000] Expressible as p + 2b² (p Prime, b ≥ 1): ≥ C (`|{9 <= n <= 1000 odd composite : exists b >= 1, p prime, n = p + 2 * b^2}| >= C  (all 332 odd composites)`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ ((((Finset.Icc 9 1000).filter (fun n => n % 2 = 1 ∧ ¬ Nat.Prime n ∧ ∃ b ∈ Finset.Icc 1 23, 2 * b ^ 2 < n ∧ Nat.Prime (n - 2 * b ^ 2))).card : ℕ) : ℝ)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem target_bound : target_pred (332) := by
  unfold target_pred
  have hc : 332 ≤ ((Finset.Icc 9 1000).filter certifiedRepresentation).card := by
    rw [← Finset.Ico_add_one_right_eq_Icc, show (1000:ℕ) + 1 = 1001 by rfl]
    rw [cardCombine 9 45 1001 (by norm_num) (by norm_num)]
    rw [cardCombine 45 81 1001 (by norm_num) (by norm_num)]
    rw [cardCombine 81 117 1001 (by norm_num) (by norm_num)]
    rw [cardCombine 117 153 1001 (by norm_num) (by norm_num)]
    rw [cardCombine 153 189 1001 (by norm_num) (by norm_num)]
    rw [cardCombine 189 225 1001 (by norm_num) (by norm_num)]
    rw [cardCombine 225 261 1001 (by norm_num) (by norm_num)]
    rw [cardCombine 261 297 1001 (by norm_num) (by norm_num)]
    rw [cardCombine 297 333 1001 (by norm_num) (by norm_num)]
    rw [cardCombine 333 369 1001 (by norm_num) (by norm_num)]
    rw [cardCombine 369 405 1001 (by norm_num) (by norm_num)]
    rw [cardCombine 405 441 1001 (by norm_num) (by norm_num)]
    rw [cardCombine 441 477 1001 (by norm_num) (by norm_num)]
    rw [cardCombine 477 513 1001 (by norm_num) (by norm_num)]
    rw [cardCombine 513 549 1001 (by norm_num) (by norm_num)]
    rw [cardCombine 549 585 1001 (by norm_num) (by norm_num)]
    rw [cardCombine 585 621 1001 (by norm_num) (by norm_num)]
    rw [cardCombine 621 657 1001 (by norm_num) (by norm_num)]
    rw [cardCombine 657 693 1001 (by norm_num) (by norm_num)]
    rw [cardCombine 693 729 1001 (by norm_num) (by norm_num)]
    rw [cardCombine 729 765 1001 (by norm_num) (by norm_num)]
    rw [cardCombine 765 801 1001 (by norm_num) (by norm_num)]
    rw [cardCombine 801 837 1001 (by norm_num) (by norm_num)]
    rw [cardCombine 837 873 1001 (by norm_num) (by norm_num)]
    rw [cardCombine 873 909 1001 (by norm_num) (by norm_num)]
    rw [cardCombine 909 945 1001 (by norm_num) (by norm_num)]
    rw [cardCombine 945 981 1001 (by norm_num) (by norm_num)]
    have bound9 := counted9
    have bound45 := counted45
    have bound81 := counted81
    have bound117 := counted117
    have bound153 := counted153
    have bound189 := counted189
    have bound225 := counted225
    have bound261 := counted261
    have bound297 := counted297
    have bound333 := counted333
    have bound369 := counted369
    have bound405 := counted405
    have bound441 := counted441
    have bound477 := counted477
    have bound513 := counted513
    have bound549 := counted549
    have bound585 := counted585
    have bound621 := counted621
    have bound657 := counted657
    have bound693 := counted693
    have bound729 := counted729
    have bound765 := counted765
    have bound801 := counted801
    have bound837 := counted837
    have bound873 := counted873
    have bound909 := counted909
    have bound945 := counted945
    have bound981 := counted981
    omega
  have he : (Finset.Icc 9 1000).filter (fun n => n % 2 = 1 ∧ ¬ Nat.Prime n ∧ ∃ b ∈ Finset.Icc 1 23, 2 * b ^ 2 < n ∧ Nat.Prime (n - 2 * b ^ 2)) =
    (Finset.Icc 9 1000).filter certifiedRepresentation := by
    apply Finset.filter_congr
    intro n _
    rfl
  rw [he]
  exact_mod_cast hc

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
