import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.Squarefree

open Classical

namespace SharpBounds

/-- Gauss–Wantzel Constructible Polygon Count #{3 ≤ n ≤ 100 : Regular n-gon Ruler-and-Compass Constructible} ≥ C (24) (`|{3 <= n <= 100 : odd_part(n) divides 3 * 5 * 17}| >= C  (20 -> sharp 24)`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ ((((Finset.Icc 3 100).filter (fun n => ∃ a ∈ Finset.Icc 0 6, ∃ d ∈ ({1, 3, 5, 15, 17, 51, 85} : Finset ℕ), n = 2 ^ a * d)).card : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (24) := by
  unfold target_pred
  let S := ({3, 4, 5, 6, 8, 10, 12, 15, 16, 17, 20, 24, 30, 32, 34, 40, 48, 51, 60, 64, 68, 80, 85, 96} : Finset ℕ)
  have hs : S ⊆ (Finset.Icc 3 100).filter
      (fun n => ∃ a ∈ Finset.Icc 0 6, ∃ d ∈ ({1, 3, 5, 15, 17, 51, 85} : Finset ℕ), n = 2^a*d) := by
    intro n hn
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine Finset.mem_filter.mpr ⟨by norm_num,?_⟩
    · exact ⟨0,by norm_num,3,by simp,by norm_num⟩
    · exact ⟨2,by norm_num,1,by simp,by norm_num⟩
    · exact ⟨0,by norm_num,5,by simp,by norm_num⟩
    · exact ⟨1,by norm_num,3,by simp,by norm_num⟩
    · exact ⟨3,by norm_num,1,by simp,by norm_num⟩
    · exact ⟨1,by norm_num,5,by simp,by norm_num⟩
    · exact ⟨2,by norm_num,3,by simp,by norm_num⟩
    · exact ⟨0,by norm_num,15,by simp,by norm_num⟩
    · exact ⟨4,by norm_num,1,by simp,by norm_num⟩
    · exact ⟨0,by norm_num,17,by simp,by norm_num⟩
    · exact ⟨2,by norm_num,5,by simp,by norm_num⟩
    · exact ⟨3,by norm_num,3,by simp,by norm_num⟩
    · exact ⟨1,by norm_num,15,by simp,by norm_num⟩
    · exact ⟨5,by norm_num,1,by simp,by norm_num⟩
    · exact ⟨1,by norm_num,17,by simp,by norm_num⟩
    · exact ⟨3,by norm_num,5,by simp,by norm_num⟩
    · exact ⟨4,by norm_num,3,by simp,by norm_num⟩
    · exact ⟨0,by norm_num,51,by simp,by norm_num⟩
    · exact ⟨2,by norm_num,15,by simp,by norm_num⟩
    · exact ⟨6,by norm_num,1,by simp,by norm_num⟩
    · exact ⟨2,by norm_num,17,by simp,by norm_num⟩
    · exact ⟨4,by norm_num,5,by simp,by norm_num⟩
    · exact ⟨0,by norm_num,85,by simp,by norm_num⟩
    · exact ⟨5,by norm_num,3,by simp,by norm_num⟩
  have hcard : S.card = 24 := by decide
  have h := Finset.card_le_card hs
  rw [hcard] at h
  exact_mod_cast h

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
