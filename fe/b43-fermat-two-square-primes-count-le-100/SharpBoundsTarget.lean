import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases

open Classical

namespace SharpBounds

/-- Count of Primes p ≤ 100 Representable as a Sum of Two Squares a² + b² (≥ C) (`|{2 <= p <= 100 prime : exists a, b in N, a^2 + b^2 = p}| >= C  (10 -> sharp 12)`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ ((((Finset.Icc 2 100).filter (fun p => Nat.Prime p ∧ ∃ a ∈ Finset.Icc 0 10, ∃ b ∈ Finset.Icc 0 10, a ^ 2 + b ^ 2 = p)).card : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
private theorem explicitFilterMember (s : Finset ℕ) (P : ℕ → Prop)
    (d : DecidablePred P) (n : ℕ) (h : n ∈ s ∧ P n) : n ∈ @Finset.filter ℕ P d s :=
  (@Finset.mem_filter ℕ P d s n).mpr h


set_option maxHeartbeats 800000 in
theorem target_bound : target_pred (12 : ℝ) := by
  let F : Finset ℕ := ([2, 5, 13, 17, 29, 37, 41, 53, 61, 73, 89, 97] : List ℕ).toFinset
  have hsub : F ⊆ (Finset.Icc 2 100).filter (fun n => Nat.Prime n ∧ ∃ a ∈ Finset.Icc 0 10, ∃ b ∈ Finset.Icc 0 10, a ^ 2 + b ^ 2 = n) := by
    intro n hn
    simp only [F, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals apply explicitFilterMember
    all_goals refine ⟨by norm_num, ?_⟩
    all_goals refine ⟨by norm_num, ?_⟩
    · exact ⟨1,by norm_num,1,by norm_num,by norm_num⟩
    · exact ⟨1,by norm_num,2,by norm_num,by norm_num⟩
    · exact ⟨2,by norm_num,3,by norm_num,by norm_num⟩
    · exact ⟨1,by norm_num,4,by norm_num,by norm_num⟩
    · exact ⟨2,by norm_num,5,by norm_num,by norm_num⟩
    · exact ⟨1,by norm_num,6,by norm_num,by norm_num⟩
    · exact ⟨4,by norm_num,5,by norm_num,by norm_num⟩
    · exact ⟨2,by norm_num,7,by norm_num,by norm_num⟩
    · exact ⟨5,by norm_num,6,by norm_num,by norm_num⟩
    · exact ⟨3,by norm_num,8,by norm_num,by norm_num⟩
    · exact ⟨5,by norm_num,8,by norm_num,by norm_num⟩
    · exact ⟨4,by norm_num,9,by norm_num,by norm_num⟩
  have hc : F.card = 12 := by decide +kernel
  have h := Finset.card_le_card hsub
  rw [hc] at h
  unfold target_pred
  exact (Nat.cast_le (α := ℝ)).2 h
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
