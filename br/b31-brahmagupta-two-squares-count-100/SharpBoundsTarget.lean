import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases

open Classical

namespace SharpBounds

/-- Certified count `≥ C` of integers `n ∈ [1, 100]` expressible as `a² + b²` (`C = 43` exact). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ (((Finset.Icc 1 100).filter (fun n => ∃ a ≤ 10, ∃ b ≤ 10, a ^ 2 + b ^ 2 = n)).card : ℝ)

end SharpBounds

namespace SharpBounds
private theorem explicitFilterMember (s : Finset ℕ) (P : ℕ → Prop)
    (d : DecidablePred P) (n : ℕ) (h : n ∈ s ∧ P n) : n ∈ @Finset.filter ℕ P d s :=
  (@Finset.mem_filter ℕ P d s n).mpr h


set_option maxHeartbeats 800000 in
theorem target_bound : target_pred (43 : ℝ) := by
  unfold target_pred
  apply (Nat.cast_le (α := ℝ)).2
  let F : Finset ℕ := ([1, 2, 4, 5, 8, 9, 10, 13, 16, 17, 18, 20, 25, 26, 29, 32, 34, 36, 37, 40, 41, 45, 49, 50, 52, 53, 58, 61, 64, 65, 68, 72, 73, 74, 80, 81, 82, 85, 89, 90, 97, 98, 100] : List ℕ).toFinset
  have hc : F.card = 43 := by decide +kernel
  calc
    43 = F.card := hc.symm
    _ ≤ _ := Finset.card_le_card (by
      intro n hn
      simp only [F, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hn
      rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num, ?_⟩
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
      · exact ⟨6,by norm_num,8,by norm_num,by norm_num⟩)
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
