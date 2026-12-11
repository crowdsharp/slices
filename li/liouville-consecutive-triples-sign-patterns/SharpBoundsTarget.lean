import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Factors
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum.Prime

open scoped Classical

namespace SharpBounds

/-- Open-Problem Frontier Constant — Hildebrand–MRT Realized Consecutive Liouville 3-Tuple Sign Pattern Count (All 8 of {±1}³ Occur) (`liouville-consecutive-triples-sign-patterns`):
    Exact count (8) of distinct length-3 ±1 sign patterns realized by consecutive values of the Liouville function. -/
def target_prop (C : ℝ) : Prop :=
  C ≤ 8 ∧
  let liouv (n : ℕ) : Bool := n.primeFactorsList.length % 2 == 0
  C ≤ (((Finset.Icc 1 40).image (fun n => (liouv n, liouv (n + 1), liouv (n + 2)))).card : ℝ)

end SharpBounds

namespace SharpBounds
private theorem pf1 : (1:ℕ).primeFactorsList.length = 0 := by
  simp
private theorem pf2 : (2:ℕ).primeFactorsList.length = 1 := by
  have h := Nat.primeFactorsList_unique (l := [2]) (show List.prod [2] = 2 by decide) ?_
  · exact h.length_eq.symm
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl <;> norm_num
private theorem pf3 : (3:ℕ).primeFactorsList.length = 1 := by
  have h := Nat.primeFactorsList_unique (l := [3]) (show List.prod [3] = 3 by decide) ?_
  · exact h.length_eq.symm
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl <;> norm_num
private theorem pf4 : (4:ℕ).primeFactorsList.length = 2 := by
  have h := Nat.primeFactorsList_unique (l := [2, 2]) (show List.prod [2, 2] = 4 by decide) ?_
  · exact h.length_eq.symm
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> norm_num
private theorem pf5 : (5:ℕ).primeFactorsList.length = 1 := by
  have h := Nat.primeFactorsList_unique (l := [5]) (show List.prod [5] = 5 by decide) ?_
  · exact h.length_eq.symm
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl <;> norm_num
private theorem pf6 : (6:ℕ).primeFactorsList.length = 2 := by
  have h := Nat.primeFactorsList_unique (l := [2, 3]) (show List.prod [2, 3] = 6 by decide) ?_
  · exact h.length_eq.symm
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> norm_num
private theorem pf8 : (8:ℕ).primeFactorsList.length = 3 := by
  have h := Nat.primeFactorsList_unique (l := [2, 2, 2]) (show List.prod [2, 2, 2] = 8 by decide) ?_
  · exact h.length_eq.symm
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> norm_num
private theorem pf9 : (9:ℕ).primeFactorsList.length = 2 := by
  have h := Nat.primeFactorsList_unique (l := [3, 3]) (show List.prod [3, 3] = 9 by decide) ?_
  · exact h.length_eq.symm
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> norm_num
private theorem pf10 : (10:ℕ).primeFactorsList.length = 2 := by
  have h := Nat.primeFactorsList_unique (l := [2, 5]) (show List.prod [2, 5] = 10 by decide) ?_
  · exact h.length_eq.symm
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> norm_num
private theorem pf11 : (11:ℕ).primeFactorsList.length = 1 := by
  have h := Nat.primeFactorsList_unique (l := [11]) (show List.prod [11] = 11 by decide) ?_
  · exact h.length_eq.symm
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl <;> norm_num
private theorem pf12 : (12:ℕ).primeFactorsList.length = 3 := by
  have h := Nat.primeFactorsList_unique (l := [2, 2, 3]) (show List.prod [2, 2, 3] = 12 by decide) ?_
  · exact h.length_eq.symm
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> norm_num
private theorem pf13 : (13:ℕ).primeFactorsList.length = 1 := by
  have h := Nat.primeFactorsList_unique (l := [13]) (show List.prod [13] = 13 by decide) ?_
  · exact h.length_eq.symm
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl <;> norm_num
private theorem pf14 : (14:ℕ).primeFactorsList.length = 2 := by
  have h := Nat.primeFactorsList_unique (l := [2, 7]) (show List.prod [2, 7] = 14 by decide) ?_
  · exact h.length_eq.symm
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> norm_num
private theorem pf15 : (15:ℕ).primeFactorsList.length = 2 := by
  have h := Nat.primeFactorsList_unique (l := [3, 5]) (show List.prod [3, 5] = 15 by decide) ?_
  · exact h.length_eq.symm
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> norm_num
private theorem pf16 : (16:ℕ).primeFactorsList.length = 4 := by
  have h := Nat.primeFactorsList_unique (l := [2, 2, 2, 2]) (show List.prod [2, 2, 2, 2] = 16 by decide) ?_
  · exact h.length_eq.symm
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> norm_num

theorem target_bound : target_prop (8) := by
  refine ⟨le_rfl, ?_⟩
  let B : Finset (Bool × Bool × Bool) := {(false, false, false), (false, false, true), (false, true, false), (false, true, true), (true, false, false), (true, false, true), (true, true, false), (true, true, true)}
  let f (n : ℕ) := (n.primeFactorsList.length % 2 == 0,
      (n+1).primeFactorsList.length % 2 == 0, (n+2).primeFactorsList.length % 2 == 0)
  change (8 : ℝ) ≤ ((Finset.Icc 1 40).image f).card
  have hc : B.card = 8 := by decide
  have hs : B ⊆ (Finset.Icc 1 40).image f := by
    intro b hb
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Finset.mem_image.mpr ⟨11,by decide,by norm_num [f,pf11, pf12, pf13]⟩
    · exact Finset.mem_image.mpr ⟨2,by decide,by norm_num [f,pf2, pf3, pf4]⟩
    · exact Finset.mem_image.mpr ⟨3,by decide,by norm_num [f,pf3, pf4, pf5]⟩
    · exact Finset.mem_image.mpr ⟨8,by decide,by norm_num [f,pf8, pf9, pf10]⟩
    · exact Finset.mem_image.mpr ⟨1,by decide,by norm_num [f,pf1, pf2, pf3]⟩
    · exact Finset.mem_image.mpr ⟨4,by decide,by norm_num [f,pf4, pf5, pf6]⟩
    · exact Finset.mem_image.mpr ⟨9,by decide,by norm_num [f,pf9, pf10, pf11]⟩
    · exact Finset.mem_image.mpr ⟨14,by decide,by norm_num [f,pf14, pf15, pf16]⟩
  have h := Finset.card_le_card hs
  rw [hc] at h
  exact_mod_cast h
end SharpBounds

#print axioms SharpBounds.target_bound
