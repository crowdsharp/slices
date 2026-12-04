import Subcubic.OddBoard
import Mathlib.Algebra.Order.Floor

/-! Real open intervals of odd natural numbers are contiguous odd boards.
Both endpoints remain strict, including when an endpoint is itself an integer. -/
namespace Subcubic
open scoped BigOperators

noncomputable def oddRealInterval (L U : ℝ) : Finset ℕ :=
  (Finset.range ⌈U⌉₊).filter (fun a => L < (a : ℝ) ∧ Odd a)

noncomputable def firstOddIndex (L : ℝ) : ℕ := ⌊(L-1)/2⌋₊+1
noncomputable def oddIndexLimit (U : ℝ) : ℕ := ⌈(U-1)/2⌉₊

theorem mem_oddRealInterval {L U : ℝ} {a : ℕ} :
    a ∈ oddRealInterval L U ↔ L < (a : ℝ) ∧ (a : ℝ) < U ∧ Odd a := by
  simp only [oddRealInterval, Finset.mem_filter, Finset.mem_range, Nat.lt_ceil]
  tauto

theorem firstOddIndex_le_iff {L : ℝ} (hL : 1 ≤ L) {j : ℕ} :
    firstOddIndex L ≤ j ↔ L < 2*(j : ℝ)+1 := by
  rw [firstOddIndex, Nat.add_one_le_iff, Nat.floor_lt (by linarith : 0 ≤ (L-1)/2)]
  constructor <;> intro h <;> linarith

theorem lt_oddIndexLimit_iff {U : ℝ} {j : ℕ} :
    j < oddIndexLimit U ↔ 2*(j : ℝ)+1 < U := by
  rw [oddIndexLimit, Nat.lt_ceil]
  constructor <;> intro h <;> linarith

theorem firstOddIndex_bounds {L : ℝ} (hL : 1 ≤ L) :
    (L-1)/2 < (firstOddIndex L : ℝ) ∧ (firstOddIndex L : ℝ) ≤ (L-1)/2+1 := by
  have hf := Nat.floor_le (by linarith : 0 ≤ (L-1)/2)
  have ht := Nat.lt_floor_add_one ((L-1)/2)
  simp only [firstOddIndex, Nat.cast_add, Nat.cast_one]
  constructor <;> linarith

theorem oddIndexLimit_bounds {U : ℝ} (hU : 1 ≤ U) :
    (U-1)/2 ≤ (oddIndexLimit U : ℝ) ∧ (oddIndexLimit U : ℝ) < (U-1)/2+1 := by
  exact ⟨Nat.le_ceil _, Nat.ceil_lt_add_one (by linarith)⟩

theorem firstOddIndex_le_limit {L U : ℝ} (hL : 1 ≤ L) (hwidth : 2 ≤ U-L) :
    firstOddIndex L ≤ oddIndexLimit U := by
  have hm := (firstOddIndex_bounds hL).2
  have hn := (oddIndexLimit_bounds (by linarith : 1 ≤ U)).1
  have hh : (firstOddIndex L : ℝ) ≤ oddIndexLimit U := by linarith only [hm,hn,hwidth]
  exact_mod_cast hh

theorem oddRealInterval_eq_board {L U : ℝ} (hL : 1 ≤ L) (hwidth : 2 ≤ U-L) :
    oddRealInterval L U = oddBoard (firstOddIndex L) (oddIndexLimit U-firstOddIndex L) := by
  have hmn := firstOddIndex_le_limit hL hwidth
  ext a
  rw [mem_oddRealInterval, mem_oddBoard, Nat.add_sub_of_le hmn]
  by_cases ho : Odd a
  · obtain ⟨t,ht⟩ := ho
    have ha : a=2*t+1 := by omega
    have hcast : (a : ℝ)=2*(t : ℝ)+1 := by exact_mod_cast ha
    have hl := firstOddIndex_le_iff hL (j := t)
    have hu := lt_oddIndexLimit_iff (U := U) (j := t)
    rw [hcast, ← hl, ← hu]
    have hoa : Odd a := ⟨t, ht⟩
    simp only [hoa, true_and, and_true]
    omega
  · simp [ho]

theorem oddRealInterval_card {L U : ℝ} (hL : 1 ≤ L) (hwidth : 2 ≤ U-L) :
    (oddRealInterval L U).card = oddIndexLimit U-firstOddIndex L := by
  rw [oddRealInterval_eq_board hL hwidth, oddBoard_card]

theorem oddRealInterval_card_error {L U : ℝ} (hL : 1 ≤ L) (hwidth : 2 ≤ U-L) :
    |((oddRealInterval L U).card : ℝ)-(U-L)/2| ≤ 1 := by
  rw [oddRealInterval_card hL hwidth,
    Nat.cast_sub (firstOddIndex_le_limit hL hwidth), abs_le]
  have hm := firstOddIndex_bounds hL
  have hn := oddIndexLimit_bounds (by linarith : 1 ≤ U)
  constructor <;> linarith only [hm.1,hm.2,hn.1,hn.2]

theorem oddRealInterval_divisibility_error {L U : ℝ} (hL : 1 ≤ L)
    (hwidth : 2 ≤ U-L) {d : ℕ} (hd : Odd d) :
    |((Oppermann.divisibleSet (oddRealInterval L U) d).card : ℝ) -
      ((oddRealInterval L U).card : ℝ)/d| < 1 := by
  rw [oddRealInterval_eq_board hL hwidth, oddBoard_card]
  exact oddBoard_divisibility_error hd _ _

theorem oddRealInterval_squarefree_remainder_sum {L U Y : ℝ} (hL : 1 ≤ L)
    (hwidth : 2 ≤ U-L) {T : Finset ℕ} (hY : 1 ≤ Y)
    (hT : ∀ d ∈ T, 1 ≤ d ∧ (d : ℝ) ≤ Y ∧ Odd d ∧ Squarefree d) :
    (∑ d ∈ T, |((Oppermann.divisibleSet (oddRealInterval L U) d).card : ℝ) -
      ((oddRealInterval L U).card : ℝ)/d|) ≤ (4/9 : ℝ)*Y+8/9 := by
  rw [oddRealInterval_eq_board hL hwidth, oddBoard_card]
  exact oddBoard_squarefree_remainder_sum hY hT _ _

end Subcubic
