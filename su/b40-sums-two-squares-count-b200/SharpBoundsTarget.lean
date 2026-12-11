import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases

open Classical

namespace SharpBounds

/-- Landau–Ramanujan Counting Function B(200) = #{1 ≤ n ≤ 200 : n = a² + b²} ≥ C (`B(200) = |{1 <= n <= 200 : exists a, b in N, a^2 + b^2 = n}| >= C  (70 -> sharp 79)`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ ((((Finset.Icc 1 200).filter (fun n => ∃ a ∈ Finset.Icc 0 15, ∃ b ∈ Finset.Icc 0 15, a ^ 2 + b ^ 2 = n)).card : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
private theorem explicitFilterMember (s : Finset ℕ) (P : ℕ → Prop)
    (d : DecidablePred P) (n : ℕ) (h : n ∈ s ∧ P n) : n ∈ @Finset.filter ℕ P d s :=
  (@Finset.mem_filter ℕ P d s n).mpr h


set_option maxHeartbeats 800000 in
theorem target_bound : target_pred (79 : ℝ) := by
  unfold target_pred
  apply (Nat.cast_le (α := ℝ)).2
  let F : Finset ℕ := ([1, 2, 4, 5, 8, 9, 10, 13, 16, 17, 18, 20, 25, 26, 29, 32, 34, 36, 37, 40, 41, 45, 49, 50, 52, 53, 58, 61, 64, 65, 68, 72, 73, 74, 80, 81, 82, 85, 89, 90, 97, 98, 100, 101, 104, 106, 109, 113, 116, 117, 121, 122, 125, 128, 130, 136, 137, 144, 145, 146, 148, 149, 153, 157, 160, 162, 164, 169, 170, 173, 178, 180, 181, 185, 193, 194, 196, 197, 200] : List ℕ).toFinset
  have hc : F.card = 79 := by decide +kernel
  calc
    79 = F.card := hc.symm
    _ ≤ _ := Finset.card_le_card (by
      intro n hn
      simp only [F, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hn
      rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · exact ⟨6,by norm_num,8,by norm_num,by norm_num⟩
      · exact ⟨1,by norm_num,10,by norm_num,by norm_num⟩
      · exact ⟨2,by norm_num,10,by norm_num,by norm_num⟩
      · exact ⟨5,by norm_num,9,by norm_num,by norm_num⟩
      · exact ⟨3,by norm_num,10,by norm_num,by norm_num⟩
      · exact ⟨7,by norm_num,8,by norm_num,by norm_num⟩
      · exact ⟨4,by norm_num,10,by norm_num,by norm_num⟩
      · exact ⟨6,by norm_num,9,by norm_num,by norm_num⟩
      · exact ⟨0,by norm_num,11,by norm_num,by norm_num⟩
      · exact ⟨1,by norm_num,11,by norm_num,by norm_num⟩
      · exact ⟨5,by norm_num,10,by norm_num,by norm_num⟩
      · exact ⟨8,by norm_num,8,by norm_num,by norm_num⟩
      · exact ⟨7,by norm_num,9,by norm_num,by norm_num⟩
      · exact ⟨6,by norm_num,10,by norm_num,by norm_num⟩
      · exact ⟨4,by norm_num,11,by norm_num,by norm_num⟩
      · exact ⟨0,by norm_num,12,by norm_num,by norm_num⟩
      · exact ⟨8,by norm_num,9,by norm_num,by norm_num⟩
      · exact ⟨5,by norm_num,11,by norm_num,by norm_num⟩
      · exact ⟨2,by norm_num,12,by norm_num,by norm_num⟩
      · exact ⟨7,by norm_num,10,by norm_num,by norm_num⟩
      · exact ⟨3,by norm_num,12,by norm_num,by norm_num⟩
      · exact ⟨6,by norm_num,11,by norm_num,by norm_num⟩
      · exact ⟨4,by norm_num,12,by norm_num,by norm_num⟩
      · exact ⟨9,by norm_num,9,by norm_num,by norm_num⟩
      · exact ⟨8,by norm_num,10,by norm_num,by norm_num⟩
      · exact ⟨5,by norm_num,12,by norm_num,by norm_num⟩
      · exact ⟨7,by norm_num,11,by norm_num,by norm_num⟩
      · exact ⟨2,by norm_num,13,by norm_num,by norm_num⟩
      · exact ⟨3,by norm_num,13,by norm_num,by norm_num⟩
      · exact ⟨6,by norm_num,12,by norm_num,by norm_num⟩
      · exact ⟨9,by norm_num,10,by norm_num,by norm_num⟩
      · exact ⟨8,by norm_num,11,by norm_num,by norm_num⟩
      · exact ⟨7,by norm_num,12,by norm_num,by norm_num⟩
      · exact ⟨5,by norm_num,13,by norm_num,by norm_num⟩
      · exact ⟨0,by norm_num,14,by norm_num,by norm_num⟩
      · exact ⟨1,by norm_num,14,by norm_num,by norm_num⟩
      · exact ⟨10,by norm_num,10,by norm_num,by norm_num⟩)
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
