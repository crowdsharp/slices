import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases

open Classical

namespace SharpBounds

/-- Exact Landau–Ramanujan Count B(100) of Positive Integers n ≤ 100 Expressible as a² + b² (`B(100) = #{1 <= n <= 100 : exists a b, n = a^2 + b^2} = C = 43`). -/
def target_pred (C : ℝ) : Prop :=
  (((Finset.Icc 1 100).filter (fun n => ∃ a ∈ Finset.range 11, ∃ b ∈ Finset.range 11, a ^ 2 + b ^ 2 = n)).card : ℝ) = C

end SharpBounds

namespace SharpBounds
private theorem explicitFilterMember (s : Finset ℕ) (P : ℕ → Prop)
    (d : DecidablePred P) (n : ℕ) (h : n ∈ s ∧ P n) : n ∈ @Finset.filter ℕ P d s :=
  (@Finset.mem_filter ℕ P d s n).mpr h

private theorem explicitFilterProperty (s : Finset ℕ) (P : ℕ → Prop)
    (d : DecidablePred P) (n : ℕ) (h : n ∈ @Finset.filter ℕ P d s) : n ∈ s ∧ P n :=
  (@Finset.mem_filter ℕ P d s n).mp h

private def sumsTable : Finset ℕ := ([1, 2, 4, 5, 8, 9, 10, 13, 16, 17, 18, 20, 25, 26, 29, 32, 34, 36, 37, 40, 41, 45, 49, 50, 52, 53, 58, 61, 64, 65, 68, 72, 73, 74, 80, 81, 82, 85, 89, 90, 97, 98, 100] : List ℕ).toFinset

set_option maxHeartbeats 1600000 in
private theorem row0 :
    ∀ b : Fin 11, 1 ≤ 0^2 + b.val^2 → 0^2 + b.val^2 ≤ 100 →
      0^2 + b.val^2 ∈ sumsTable := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem row1 :
    ∀ b : Fin 11, 1 ≤ 1^2 + b.val^2 → 1^2 + b.val^2 ≤ 100 →
      1^2 + b.val^2 ∈ sumsTable := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem row2 :
    ∀ b : Fin 11, 1 ≤ 2^2 + b.val^2 → 2^2 + b.val^2 ≤ 100 →
      2^2 + b.val^2 ∈ sumsTable := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem row3 :
    ∀ b : Fin 11, 1 ≤ 3^2 + b.val^2 → 3^2 + b.val^2 ≤ 100 →
      3^2 + b.val^2 ∈ sumsTable := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem row4 :
    ∀ b : Fin 11, 1 ≤ 4^2 + b.val^2 → 4^2 + b.val^2 ≤ 100 →
      4^2 + b.val^2 ∈ sumsTable := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem row5 :
    ∀ b : Fin 11, 1 ≤ 5^2 + b.val^2 → 5^2 + b.val^2 ≤ 100 →
      5^2 + b.val^2 ∈ sumsTable := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem row6 :
    ∀ b : Fin 11, 1 ≤ 6^2 + b.val^2 → 6^2 + b.val^2 ≤ 100 →
      6^2 + b.val^2 ∈ sumsTable := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem row7 :
    ∀ b : Fin 11, 1 ≤ 7^2 + b.val^2 → 7^2 + b.val^2 ≤ 100 →
      7^2 + b.val^2 ∈ sumsTable := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem row8 :
    ∀ b : Fin 11, 1 ≤ 8^2 + b.val^2 → 8^2 + b.val^2 ≤ 100 →
      8^2 + b.val^2 ∈ sumsTable := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem row9 :
    ∀ b : Fin 11, 1 ≤ 9^2 + b.val^2 → 9^2 + b.val^2 ≤ 100 →
      9^2 + b.val^2 ∈ sumsTable := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem row10 :
    ∀ b : Fin 11, 1 ≤ 10^2 + b.val^2 → 10^2 + b.val^2 ≤ 100 →
      10^2 + b.val^2 ∈ sumsTable := by
  decide +kernel

private theorem countUpper :
    ((Finset.Icc 1 100).filter (fun n => ∃ a ∈ Finset.range 11,
      ∃ b ∈ Finset.range 11, a^2 + b^2 = n)).card ≤ 43 := by
  have hsub : (Finset.Icc 1 100).filter (fun n => ∃ a ∈ Finset.range 11,
      ∃ b ∈ Finset.range 11, a^2 + b^2 = n) ⊆ sumsTable := by
    intro n hn
    obtain ⟨hh,a,ha,b,hb,rfl⟩ := explicitFilterProperty _ _ _ _ hn
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hh
    have ha' : a ≤ 10 := by have h := Finset.mem_range.mp ha; omega
    have hb' : b < 11 := by have h := Finset.mem_range.mp hb; omega
    interval_cases a
    · exact row0 ⟨b,hb'⟩ hl hu
    · exact row1 ⟨b,hb'⟩ hl hu
    · exact row2 ⟨b,hb'⟩ hl hu
    · exact row3 ⟨b,hb'⟩ hl hu
    · exact row4 ⟨b,hb'⟩ hl hu
    · exact row5 ⟨b,hb'⟩ hl hu
    · exact row6 ⟨b,hb'⟩ hl hu
    · exact row7 ⟨b,hb'⟩ hl hu
    · exact row8 ⟨b,hb'⟩ hl hu
    · exact row9 ⟨b,hb'⟩ hl hu
    · exact row10 ⟨b,hb'⟩ hl hu
  have hc : sumsTable.card = 43 := by decide +kernel
  rw [← hc]
  exact Finset.card_le_card hsub

set_option maxHeartbeats 800000 in
theorem target_bound : target_pred (43 : ℝ) := by
  have hsub : sumsTable ⊆ (Finset.Icc 1 100).filter (fun n => ∃ a ∈ Finset.range 11,
      ∃ b ∈ Finset.range 11, a^2 + b^2 = n) := by
    intro n hn
    simp only [sumsTable,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals apply explicitFilterMember
    all_goals refine ⟨by norm_num,?_⟩
    · exact ⟨0,by norm_num,1,by norm_num,by norm_num⟩
    · exact ⟨1,by norm_num,1,by norm_num,by norm_num⟩
    · exact ⟨0,by norm_num,2,by norm_num,by norm_num⟩
    · exact ⟨1,by norm_num,2,by norm_num,by norm_num⟩
    · exact ⟨2,by norm_num,2,by norm_num,by norm_num⟩
    · exact ⟨0,by norm_num,3,by norm_num,by norm_num⟩
    · exact ⟨1,by norm_num,3,by norm_num,by norm_num⟩
    · exact ⟨2,by norm_num,3,by norm_num,by norm_num⟩
    · exact ⟨0,by norm_num,4,by norm_num,by norm_num⟩
    · exact ⟨1,by norm_num,4,by norm_num,by norm_num⟩
    · exact ⟨3,by norm_num,3,by norm_num,by norm_num⟩
    · exact ⟨2,by norm_num,4,by norm_num,by norm_num⟩
    · exact ⟨3,by norm_num,4,by norm_num,by norm_num⟩
    · exact ⟨1,by norm_num,5,by norm_num,by norm_num⟩
    · exact ⟨2,by norm_num,5,by norm_num,by norm_num⟩
    · exact ⟨4,by norm_num,4,by norm_num,by norm_num⟩
    · exact ⟨3,by norm_num,5,by norm_num,by norm_num⟩
    · exact ⟨0,by norm_num,6,by norm_num,by norm_num⟩
    · exact ⟨1,by norm_num,6,by norm_num,by norm_num⟩
    · exact ⟨2,by norm_num,6,by norm_num,by norm_num⟩
    · exact ⟨4,by norm_num,5,by norm_num,by norm_num⟩
    · exact ⟨3,by norm_num,6,by norm_num,by norm_num⟩
    · exact ⟨0,by norm_num,7,by norm_num,by norm_num⟩
    · exact ⟨5,by norm_num,5,by norm_num,by norm_num⟩
    · exact ⟨4,by norm_num,6,by norm_num,by norm_num⟩
    · exact ⟨2,by norm_num,7,by norm_num,by norm_num⟩
    · exact ⟨3,by norm_num,7,by norm_num,by norm_num⟩
    · exact ⟨5,by norm_num,6,by norm_num,by norm_num⟩
    · exact ⟨0,by norm_num,8,by norm_num,by norm_num⟩
    · exact ⟨4,by norm_num,7,by norm_num,by norm_num⟩
    · exact ⟨2,by norm_num,8,by norm_num,by norm_num⟩
    · exact ⟨6,by norm_num,6,by norm_num,by norm_num⟩
    · exact ⟨3,by norm_num,8,by norm_num,by norm_num⟩
    · exact ⟨5,by norm_num,7,by norm_num,by norm_num⟩
    · exact ⟨4,by norm_num,8,by norm_num,by norm_num⟩
    · exact ⟨0,by norm_num,9,by norm_num,by norm_num⟩
    · exact ⟨1,by norm_num,9,by norm_num,by norm_num⟩
    · exact ⟨6,by norm_num,7,by norm_num,by norm_num⟩
    · exact ⟨5,by norm_num,8,by norm_num,by norm_num⟩
    · exact ⟨3,by norm_num,9,by norm_num,by norm_num⟩
    · exact ⟨4,by norm_num,9,by norm_num,by norm_num⟩
    · exact ⟨7,by norm_num,7,by norm_num,by norm_num⟩
    · exact ⟨6,by norm_num,8,by norm_num,by norm_num⟩
  have hl := Finset.card_le_card hsub
  have hc : sumsTable.card = 43 := by decide +kernel
  rw [hc] at hl
  unfold target_pred
  exact_mod_cast (le_antisymm countUpper hl : _ = 43)
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
