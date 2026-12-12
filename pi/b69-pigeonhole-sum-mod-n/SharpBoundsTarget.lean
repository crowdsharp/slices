import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

open Classical

namespace SharpBounds

/-- Contiguous zero-sum subarray in `ZMod 4` (`C = 0`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ a : Fin 4 → ZMod 4,
    ∃ i j : ℕ, i < j ∧ j ≤ 4 ∧
      (((∑ k ∈ (Finset.univ : Finset (Fin 4)).filter (fun k => i ≤ k.1 ∧ k.1 < j), a k).val) : ℝ) ≤ C

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (0) := by
  intro a
  let s (i : ℕ) := (Finset.univ : Finset (Fin 4)).filter (fun k => k.1 < i)
  let pref (i : Fin 5) : ZMod 4 := ∑ k ∈ s i.1, a k
  have hnot : ¬ Function.Injective pref := by
    intro h
    have hc := Fintype.card_le_of_injective pref h
    norm_num [ZMod.card] at hc
  obtain ⟨i,j,he,hne⟩ := Function.not_injective_iff.mp hnot
  have usePair (i j : Fin 5) (h : i<j) (hp : pref i = pref j) :
      ∃ l r : ℕ, l<r ∧ r≤4 ∧
        (((∑ k ∈ (Finset.univ : Finset (Fin 4)).filter (fun k => l≤k.1 ∧ k.1<r),a k).val):ℝ) ≤ 0 := by
    have hs : s i.1 ⊆ s j.1 := by
      intro k hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt_trans (Finset.mem_filter.mp hk).2 h⟩
    have heq : s j.1 \ s i.1 = (Finset.univ : Finset (Fin 4)).filter (fun k => i.1≤k.1 ∧ k.1<j.1) := by
      ext k
      simp [s,and_comm]
    have hsum := Finset.sum_sdiff (f:=a) hs
    change (∑ k ∈ s j.1 \ s i.1,a k) + pref i = pref j at hsum
    rw [heq,← hp] at hsum
    have hz := add_right_cancel (hsum.trans (zero_add (pref i)).symm)
    refine ⟨i.1,j.1,h,by omega,?_⟩
    simp [hz]
  rcases lt_or_gt_of_ne hne with hi|hj
  · exact usePair i j hi he
  · exact usePair j i hj he.symm

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
