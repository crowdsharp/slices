import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat

open Classical

namespace SharpBounds

/-- Exact count of integers `1 ≤ n ≤ 100` representable as `a^2 + b^2` (`C = 43`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let N : ℕ := 100
  C ≤ (((Finset.Icc 1 N).filter (fun n => ∃ a ∈ Finset.range 11, ∃ b ∈ Finset.range 11, a^2 + b^2 = n)).card : ℝ)

end SharpBounds

namespace SharpBounds

private def witnesses : Finset ℕ := {1, 2, 4, 5, 8, 9, 10, 13, 16, 17, 18, 20, 25, 26, 29, 32, 34, 36, 37, 40, 41, 45, 49, 50, 52, 53, 58, 61, 64, 65, 68, 72, 73, 74, 80, 81, 82, 85, 89, 90, 97, 98, 100}

theorem target_bound : target_pred (43) := by
  unfold target_pred
  dsimp only
  have hsub : witnesses ⊆ (Finset.Icc 1 100).filter
      (fun n => ∃ a ∈ Finset.range 11, ∃ b ∈ Finset.range 11, a^2+b^2=n) := by
    intro n hn
    simp only [witnesses, Finset.mem_insert,Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨by decide, 1, by decide, 0, by decide, by decide⟩
    · exact Finset.mem_filter.mpr ⟨by decide, 1, by decide, 1, by decide, by decide⟩
    · exact Finset.mem_filter.mpr ⟨by decide, 2, by decide, 0, by decide, by decide⟩
    · exact Finset.mem_filter.mpr ⟨by decide, 2, by decide, 1, by decide, by decide⟩
    · exact Finset.mem_filter.mpr ⟨by decide, 2, by decide, 2, by decide, by decide⟩
    · exact Finset.mem_filter.mpr ⟨by decide, 3, by decide, 0, by decide, by decide⟩
    · exact Finset.mem_filter.mpr ⟨by decide, 3, by decide, 1, by decide, by decide⟩
    · exact Finset.mem_filter.mpr ⟨by decide, 3, by decide, 2, by decide, by decide⟩
    · exact Finset.mem_filter.mpr ⟨by decide, 4, by decide, 0, by decide, by decide⟩
    · exact Finset.mem_filter.mpr ⟨by decide, 4, by decide, 1, by decide, by decide⟩
    · exact Finset.mem_filter.mpr ⟨by decide, 3, by decide, 3, by decide, by decide⟩
    · exact Finset.mem_filter.mpr ⟨by decide, 4, by decide, 2, by decide, by decide⟩
    · exact Finset.mem_filter.mpr ⟨by decide, 5, by decide, 0, by decide, by decide⟩
    · exact Finset.mem_filter.mpr ⟨by decide, 5, by decide, 1, by decide, by decide⟩
    · exact Finset.mem_filter.mpr ⟨by decide, 5, by decide, 2, by decide, by decide⟩
    · exact Finset.mem_filter.mpr ⟨by decide, 4, by decide, 4, by decide, by decide⟩
    · exact Finset.mem_filter.mpr ⟨by decide, 5, by decide, 3, by decide, by decide⟩
    · exact Finset.mem_filter.mpr ⟨by decide, 6, by decide, 0, by decide, by decide⟩
    · exact Finset.mem_filter.mpr ⟨by decide, 6, by decide, 1, by decide, by decide⟩
    · exact Finset.mem_filter.mpr ⟨by decide, 6, by decide, 2, by decide, by decide⟩
    · exact Finset.mem_filter.mpr ⟨by decide, 5, by decide, 4, by decide, by decide⟩
    · exact Finset.mem_filter.mpr ⟨by decide, 6, by decide, 3, by decide, by decide⟩
    · exact Finset.mem_filter.mpr ⟨by decide, 7, by decide, 0, by decide, by decide⟩
    · exact Finset.mem_filter.mpr ⟨by decide, 7, by decide, 1, by decide, by decide⟩
    · exact Finset.mem_filter.mpr ⟨by decide, 6, by decide, 4, by decide, by decide⟩
    · exact Finset.mem_filter.mpr ⟨by decide, 7, by decide, 2, by decide, by decide⟩
    · exact Finset.mem_filter.mpr ⟨by decide, 7, by decide, 3, by decide, by decide⟩
    · exact Finset.mem_filter.mpr ⟨by decide, 6, by decide, 5, by decide, by decide⟩
    · exact Finset.mem_filter.mpr ⟨by decide, 8, by decide, 0, by decide, by decide⟩
    · exact Finset.mem_filter.mpr ⟨by decide, 8, by decide, 1, by decide, by decide⟩
    · exact Finset.mem_filter.mpr ⟨by decide, 8, by decide, 2, by decide, by decide⟩
    · exact Finset.mem_filter.mpr ⟨by decide, 6, by decide, 6, by decide, by decide⟩
    · exact Finset.mem_filter.mpr ⟨by decide, 8, by decide, 3, by decide, by decide⟩
    · exact Finset.mem_filter.mpr ⟨by decide, 7, by decide, 5, by decide, by decide⟩
    · exact Finset.mem_filter.mpr ⟨by decide, 8, by decide, 4, by decide, by decide⟩
    · exact Finset.mem_filter.mpr ⟨by decide, 9, by decide, 0, by decide, by decide⟩
    · exact Finset.mem_filter.mpr ⟨by decide, 9, by decide, 1, by decide, by decide⟩
    · exact Finset.mem_filter.mpr ⟨by decide, 9, by decide, 2, by decide, by decide⟩
    · exact Finset.mem_filter.mpr ⟨by decide, 8, by decide, 5, by decide, by decide⟩
    · exact Finset.mem_filter.mpr ⟨by decide, 9, by decide, 3, by decide, by decide⟩
    · exact Finset.mem_filter.mpr ⟨by decide, 9, by decide, 4, by decide, by decide⟩
    · exact Finset.mem_filter.mpr ⟨by decide, 7, by decide, 7, by decide, by decide⟩
    · exact Finset.mem_filter.mpr ⟨by decide, 10, by decide, 0, by decide, by decide⟩
  have hc := Finset.card_le_card hsub
  rw [show witnesses.card = 43 by decide] at hc
  exact_mod_cast hc

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
