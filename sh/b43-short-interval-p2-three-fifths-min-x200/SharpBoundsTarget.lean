import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Factors
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Linarith

open Classical

namespace SharpBounds

/-- Minimum P₂ Count in Exponent-3/5 Windows [x, x + ⌊x^{3/5}⌋] Across 50 ≤ x ≤ 200 (≥ C) (`min_{50 <= x <= 200, h^5 <= x^3 < (h+1)^5} |{x <= m <= x + h : Omega(m) <= 2}| >= C  (3 -> sharp 6)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ x ∈ Finset.Icc 50 200, ∀ h ∈ Finset.Icc 1 30, h ^ 5 ≤ x ^ 3 ∧ x ^ 3 < (h + 1) ^ 5 → C ≤ ((((Finset.Icc x (x + h)).filter (fun m => Nat.Prime m ∨ ∃ p ∈ Finset.Icc 2 m, Nat.Prime p ∧ p ∣ m ∧ Nat.Prime (m / p))).card : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
private theorem explicitFilterMember (s : Finset ℕ) (P : ℕ → Prop)
    (d : DecidablePred P) (n : ℕ) (h : n ∈ s ∧ P n) : n ∈ @Finset.filter ℕ P d s :=
  (@Finset.mem_filter ℕ P d s n).mpr h

private noncomputable def shortSet (x h : ℕ) : Finset ℕ :=
  (Finset.Icc x (x + h)).filter (fun m => Nat.Prime m ∨ ∃ p ∈ Finset.Icc 2 m, Nat.Prime p ∧ p ∣ m ∧ Nat.Prime (m / p))


set_option maxHeartbeats 1200000 in
private theorem window50 (x : ℕ) (hx : 50 ≤ x) (hu : x ≤ 64) :
    ∃ h : ℕ, h^5 ≤ x^3 ∧ 6 ≤ (shortSet x h).card := by
  interval_cases x
  · refine ⟨10,by norm_num,?_⟩
    let F : Finset ℕ := {51,53,55,57,58,59}
    have hsub : F ⊆ shortSet 50 10 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨5,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨10,by norm_num,?_⟩
    let F : Finset ℕ := {51,53,55,57,58,59}
    have hsub : F ⊆ shortSet 51 10 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨5,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨10,by norm_num,?_⟩
    let F : Finset ℕ := {53,55,57,58,59,61}
    have hsub : F ⊆ shortSet 52 10 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨5,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨10,by norm_num,?_⟩
    let F : Finset ℕ := {53,55,57,58,59,61}
    have hsub : F ⊆ shortSet 53 10 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨5,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨10,by norm_num,?_⟩
    let F : Finset ℕ := {55,57,58,59,61,62}
    have hsub : F ⊆ shortSet 54 10 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inr ⟨5,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨11,by norm_num,?_⟩
    let F : Finset ℕ := {55,57,58,59,61,62}
    have hsub : F ⊆ shortSet 55 11 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inr ⟨5,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨11,by norm_num,?_⟩
    let F : Finset ℕ := {57,58,59,61,62,65}
    have hsub : F ⊆ shortSet 56 11 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨5,by norm_num,by norm_num,by norm_num,by norm_num⟩
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨11,by norm_num,?_⟩
    let F : Finset ℕ := {57,58,59,61,62,65}
    have hsub : F ⊆ shortSet 57 11 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨5,by norm_num,by norm_num,by norm_num,by norm_num⟩
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨11,by norm_num,?_⟩
    let F : Finset ℕ := {58,59,61,62,65,67}
    have hsub : F ⊆ shortSet 58 11 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨5,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨11,by norm_num,?_⟩
    let F : Finset ℕ := {59,61,62,65,67,69}
    have hsub : F ⊆ shortSet 59 11 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨5,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨11,by norm_num,?_⟩
    let F : Finset ℕ := {61,62,65,67,69,71}
    have hsub : F ⊆ shortSet 60 11 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨5,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨11,by norm_num,?_⟩
    let F : Finset ℕ := {61,62,65,67,69,71}
    have hsub : F ⊆ shortSet 61 11 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨5,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨11,by norm_num,?_⟩
    let F : Finset ℕ := {62,65,67,69,71,73}
    have hsub : F ⊆ shortSet 62 11 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨5,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨12,by norm_num,?_⟩
    let F : Finset ℕ := {65,67,69,71,73,74}
    have hsub : F ⊆ shortSet 63 12 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inr ⟨5,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨12,by norm_num,?_⟩
    let F : Finset ℕ := {65,67,69,71,73,74}
    have hsub : F ⊆ shortSet 64 12 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inr ⟨5,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub

set_option maxHeartbeats 1200000 in
private theorem window65 (x : ℕ) (hx : 65 ≤ x) (hu : x ≤ 79) :
    ∃ h : ℕ, h^5 ≤ x^3 ∧ 6 ≤ (shortSet x h).card := by
  interval_cases x
  · refine ⟨12,by norm_num,?_⟩
    let F : Finset ℕ := {65,67,69,71,73,74}
    have hsub : F ⊆ shortSet 65 12 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inr ⟨5,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨12,by norm_num,?_⟩
    let F : Finset ℕ := {67,69,71,73,74,77}
    have hsub : F ⊆ shortSet 66 12 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨7,by norm_num,by norm_num,by norm_num,by norm_num⟩
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨12,by norm_num,?_⟩
    let F : Finset ℕ := {67,69,71,73,74,77}
    have hsub : F ⊆ shortSet 67 12 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨7,by norm_num,by norm_num,by norm_num,by norm_num⟩
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨12,by norm_num,?_⟩
    let F : Finset ℕ := {69,71,73,74,77,79}
    have hsub : F ⊆ shortSet 68 12 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨7,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨12,by norm_num,?_⟩
    let F : Finset ℕ := {69,71,73,74,77,79}
    have hsub : F ⊆ shortSet 69 12 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨7,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨12,by norm_num,?_⟩
    let F : Finset ℕ := {71,73,74,77,79,82}
    have hsub : F ⊆ shortSet 70 12 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨7,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨12,by norm_num,?_⟩
    let F : Finset ℕ := {71,73,74,77,79,82}
    have hsub : F ⊆ shortSet 71 12 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨7,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨13,by norm_num,?_⟩
    let F : Finset ℕ := {73,74,77,79,82,83}
    have hsub : F ⊆ shortSet 72 13 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨7,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨13,by norm_num,?_⟩
    let F : Finset ℕ := {73,74,77,79,82,83}
    have hsub : F ⊆ shortSet 73 13 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨7,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨13,by norm_num,?_⟩
    let F : Finset ℕ := {74,77,79,82,83,85}
    have hsub : F ⊆ shortSet 74 13 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨7,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨5,by norm_num,by norm_num,by norm_num,by norm_num⟩
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨13,by norm_num,?_⟩
    let F : Finset ℕ := {77,79,82,83,85,86}
    have hsub : F ⊆ shortSet 75 13 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inr ⟨7,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨5,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨13,by norm_num,?_⟩
    let F : Finset ℕ := {77,79,82,83,85,86}
    have hsub : F ⊆ shortSet 76 13 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inr ⟨7,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨5,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨13,by norm_num,?_⟩
    let F : Finset ℕ := {77,79,82,83,85,86}
    have hsub : F ⊆ shortSet 77 13 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inr ⟨7,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨5,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨13,by norm_num,?_⟩
    let F : Finset ℕ := {79,82,83,85,86,87}
    have hsub : F ⊆ shortSet 78 13 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨5,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨13,by norm_num,?_⟩
    let F : Finset ℕ := {79,82,83,85,86,87}
    have hsub : F ⊆ shortSet 79 13 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨5,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub

set_option maxHeartbeats 1200000 in
private theorem window80 (x : ℕ) (hx : 80 ≤ x) (hu : x ≤ 94) :
    ∃ h : ℕ, h^5 ≤ x^3 ∧ 6 ≤ (shortSet x h).card := by
  interval_cases x
  · refine ⟨13,by norm_num,?_⟩
    let F : Finset ℕ := {82,83,85,86,87,89}
    have hsub : F ⊆ shortSet 80 13 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨5,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨13,by norm_num,?_⟩
    let F : Finset ℕ := {82,83,85,86,87,89}
    have hsub : F ⊆ shortSet 81 13 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨5,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨14,by norm_num,?_⟩
    let F : Finset ℕ := {82,83,85,86,87,89}
    have hsub : F ⊆ shortSet 82 14 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨5,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨14,by norm_num,?_⟩
    let F : Finset ℕ := {83,85,86,87,89,91}
    have hsub : F ⊆ shortSet 83 14 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨5,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨7,by norm_num,by norm_num,by norm_num,by norm_num⟩
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨14,by norm_num,?_⟩
    let F : Finset ℕ := {85,86,87,89,91,93}
    have hsub : F ⊆ shortSet 84 14 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inr ⟨5,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨7,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨14,by norm_num,?_⟩
    let F : Finset ℕ := {85,86,87,89,91,93}
    have hsub : F ⊆ shortSet 85 14 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inr ⟨5,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨7,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨14,by norm_num,?_⟩
    let F : Finset ℕ := {86,87,89,91,93,94}
    have hsub : F ⊆ shortSet 86 14 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨7,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨14,by norm_num,?_⟩
    let F : Finset ℕ := {87,89,91,93,94,95}
    have hsub : F ⊆ shortSet 87 14 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨7,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨5,by norm_num,by norm_num,by norm_num,by norm_num⟩
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨14,by norm_num,?_⟩
    let F : Finset ℕ := {89,91,93,94,95,97}
    have hsub : F ⊆ shortSet 88 14 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨7,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨5,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨14,by norm_num,?_⟩
    let F : Finset ℕ := {89,91,93,94,95,97}
    have hsub : F ⊆ shortSet 89 14 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨7,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨5,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨14,by norm_num,?_⟩
    let F : Finset ℕ := {91,93,94,95,97,101}
    have hsub : F ⊆ shortSet 90 14 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inr ⟨7,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨5,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨14,by norm_num,?_⟩
    let F : Finset ℕ := {91,93,94,95,97,101}
    have hsub : F ⊆ shortSet 91 14 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inr ⟨7,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨5,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨15,by norm_num,?_⟩
    let F : Finset ℕ := {93,94,95,97,101,103}
    have hsub : F ⊆ shortSet 92 15 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨5,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨15,by norm_num,?_⟩
    let F : Finset ℕ := {93,94,95,97,101,103}
    have hsub : F ⊆ shortSet 93 15 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨5,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨15,by norm_num,?_⟩
    let F : Finset ℕ := {94,95,97,101,103,106}
    have hsub : F ⊆ shortSet 94 15 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨5,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub

set_option maxHeartbeats 1200000 in
private theorem window95 (x : ℕ) (hx : 95 ≤ x) (hu : x ≤ 109) :
    ∃ h : ℕ, h^5 ≤ x^3 ∧ 6 ≤ (shortSet x h).card := by
  interval_cases x
  · refine ⟨15,by norm_num,?_⟩
    let F : Finset ℕ := {95,97,101,103,106,107}
    have hsub : F ⊆ shortSet 95 15 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inr ⟨5,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨15,by norm_num,?_⟩
    let F : Finset ℕ := {97,101,103,106,107,109}
    have hsub : F ⊆ shortSet 96 15 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨15,by norm_num,?_⟩
    let F : Finset ℕ := {97,101,103,106,107,109}
    have hsub : F ⊆ shortSet 97 15 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨15,by norm_num,?_⟩
    let F : Finset ℕ := {101,103,106,107,109,111}
    have hsub : F ⊆ shortSet 98 15 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨15,by norm_num,?_⟩
    let F : Finset ℕ := {101,103,106,107,109,111}
    have hsub : F ⊆ shortSet 99 15 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨15,by norm_num,?_⟩
    let F : Finset ℕ := {101,103,106,107,109,111}
    have hsub : F ⊆ shortSet 100 15 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨15,by norm_num,?_⟩
    let F : Finset ℕ := {101,103,106,107,109,111}
    have hsub : F ⊆ shortSet 101 15 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨16,by norm_num,?_⟩
    let F : Finset ℕ := {103,106,107,109,111,113}
    have hsub : F ⊆ shortSet 102 16 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨16,by norm_num,?_⟩
    let F : Finset ℕ := {103,106,107,109,111,113}
    have hsub : F ⊆ shortSet 103 16 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨16,by norm_num,?_⟩
    let F : Finset ℕ := {106,107,109,111,113,115}
    have hsub : F ⊆ shortSet 104 16 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨5,by norm_num,by norm_num,by norm_num,by norm_num⟩
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨16,by norm_num,?_⟩
    let F : Finset ℕ := {106,107,109,111,113,115}
    have hsub : F ⊆ shortSet 105 16 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨5,by norm_num,by norm_num,by norm_num,by norm_num⟩
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨16,by norm_num,?_⟩
    let F : Finset ℕ := {106,107,109,111,113,115}
    have hsub : F ⊆ shortSet 106 16 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨5,by norm_num,by norm_num,by norm_num,by norm_num⟩
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨16,by norm_num,?_⟩
    let F : Finset ℕ := {107,109,111,113,115,118}
    have hsub : F ⊆ shortSet 107 16 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨5,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨16,by norm_num,?_⟩
    let F : Finset ℕ := {109,111,113,115,118,119}
    have hsub : F ⊆ shortSet 108 16 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨5,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨7,by norm_num,by norm_num,by norm_num,by norm_num⟩
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨16,by norm_num,?_⟩
    let F : Finset ℕ := {109,111,113,115,118,119}
    have hsub : F ⊆ shortSet 109 16 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨5,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨7,by norm_num,by norm_num,by norm_num,by norm_num⟩
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub

set_option maxHeartbeats 1200000 in
private theorem window110 (x : ℕ) (hx : 110 ≤ x) (hu : x ≤ 124) :
    ∃ h : ℕ, h^5 ≤ x^3 ∧ 6 ≤ (shortSet x h).card := by
  interval_cases x
  · refine ⟨16,by norm_num,?_⟩
    let F : Finset ℕ := {111,113,115,118,119,121}
    have hsub : F ⊆ shortSet 110 16 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨5,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨7,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨11,by norm_num,by norm_num,by norm_num,by norm_num⟩
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨16,by norm_num,?_⟩
    let F : Finset ℕ := {111,113,115,118,119,121}
    have hsub : F ⊆ shortSet 111 16 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨5,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨7,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨11,by norm_num,by norm_num,by norm_num,by norm_num⟩
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨16,by norm_num,?_⟩
    let F : Finset ℕ := {113,115,118,119,121,122}
    have hsub : F ⊆ shortSet 112 16 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨5,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨7,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨11,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨17,by norm_num,?_⟩
    let F : Finset ℕ := {113,115,118,119,121,122}
    have hsub : F ⊆ shortSet 113 17 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨5,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨7,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨11,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨17,by norm_num,?_⟩
    let F : Finset ℕ := {115,118,119,121,122,123}
    have hsub : F ⊆ shortSet 114 17 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inr ⟨5,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨7,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨11,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨17,by norm_num,?_⟩
    let F : Finset ℕ := {115,118,119,121,122,123}
    have hsub : F ⊆ shortSet 115 17 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inr ⟨5,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨7,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨11,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨17,by norm_num,?_⟩
    let F : Finset ℕ := {118,119,121,122,123,127}
    have hsub : F ⊆ shortSet 116 17 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨7,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨11,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨17,by norm_num,?_⟩
    let F : Finset ℕ := {118,119,121,122,123,127}
    have hsub : F ⊆ shortSet 117 17 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨7,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨11,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨17,by norm_num,?_⟩
    let F : Finset ℕ := {118,119,121,122,123,127}
    have hsub : F ⊆ shortSet 118 17 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨7,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨11,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨17,by norm_num,?_⟩
    let F : Finset ℕ := {119,121,122,123,127,129}
    have hsub : F ⊆ shortSet 119 17 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inr ⟨7,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨11,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨17,by norm_num,?_⟩
    let F : Finset ℕ := {121,122,123,127,129,131}
    have hsub : F ⊆ shortSet 120 17 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inr ⟨11,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨17,by norm_num,?_⟩
    let F : Finset ℕ := {121,122,123,127,129,131}
    have hsub : F ⊆ shortSet 121 17 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inr ⟨11,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨17,by norm_num,?_⟩
    let F : Finset ℕ := {122,123,127,129,131,133}
    have hsub : F ⊆ shortSet 122 17 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨7,by norm_num,by norm_num,by norm_num,by norm_num⟩
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨17,by norm_num,?_⟩
    let F : Finset ℕ := {123,127,129,131,133,134}
    have hsub : F ⊆ shortSet 123 17 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨7,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨18,by norm_num,?_⟩
    let F : Finset ℕ := {127,129,131,133,134,137}
    have hsub : F ⊆ shortSet 124 18 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨7,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub

set_option maxHeartbeats 1200000 in
private theorem window125 (x : ℕ) (hx : 125 ≤ x) (hu : x ≤ 139) :
    ∃ h : ℕ, h^5 ≤ x^3 ∧ 6 ≤ (shortSet x h).card := by
  interval_cases x
  · refine ⟨18,by norm_num,?_⟩
    let F : Finset ℕ := {127,129,131,133,134,137}
    have hsub : F ⊆ shortSet 125 18 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨7,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨18,by norm_num,?_⟩
    let F : Finset ℕ := {127,129,131,133,134,137}
    have hsub : F ⊆ shortSet 126 18 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨7,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨18,by norm_num,?_⟩
    let F : Finset ℕ := {127,129,131,133,134,137}
    have hsub : F ⊆ shortSet 127 18 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨7,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨18,by norm_num,?_⟩
    let F : Finset ℕ := {129,131,133,134,137,139}
    have hsub : F ⊆ shortSet 128 18 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨7,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨18,by norm_num,?_⟩
    let F : Finset ℕ := {129,131,133,134,137,139}
    have hsub : F ⊆ shortSet 129 18 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨7,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨18,by norm_num,?_⟩
    let F : Finset ℕ := {131,133,134,137,139,141}
    have hsub : F ⊆ shortSet 130 18 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨7,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨18,by norm_num,?_⟩
    let F : Finset ℕ := {131,133,134,137,139,141}
    have hsub : F ⊆ shortSet 131 18 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨7,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨18,by norm_num,?_⟩
    let F : Finset ℕ := {133,134,137,139,141,142}
    have hsub : F ⊆ shortSet 132 18 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inr ⟨7,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨18,by norm_num,?_⟩
    let F : Finset ℕ := {133,134,137,139,141,142}
    have hsub : F ⊆ shortSet 133 18 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inr ⟨7,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨18,by norm_num,?_⟩
    let F : Finset ℕ := {134,137,139,141,142,143}
    have hsub : F ⊆ shortSet 134 18 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨11,by norm_num,by norm_num,by norm_num,by norm_num⟩
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨18,by norm_num,?_⟩
    let F : Finset ℕ := {137,139,141,142,143,145}
    have hsub : F ⊆ shortSet 135 18 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨11,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨5,by norm_num,by norm_num,by norm_num,by norm_num⟩
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨19,by norm_num,?_⟩
    let F : Finset ℕ := {137,139,141,142,143,145}
    have hsub : F ⊆ shortSet 136 19 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨11,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨5,by norm_num,by norm_num,by norm_num,by norm_num⟩
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨19,by norm_num,?_⟩
    let F : Finset ℕ := {137,139,141,142,143,145}
    have hsub : F ⊆ shortSet 137 19 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨11,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨5,by norm_num,by norm_num,by norm_num,by norm_num⟩
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨19,by norm_num,?_⟩
    let F : Finset ℕ := {139,141,142,143,145,146}
    have hsub : F ⊆ shortSet 138 19 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨11,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨5,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨19,by norm_num,?_⟩
    let F : Finset ℕ := {139,141,142,143,145,146}
    have hsub : F ⊆ shortSet 139 19 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨11,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨5,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub

set_option maxHeartbeats 1200000 in
private theorem window140 (x : ℕ) (hx : 140 ≤ x) (hu : x ≤ 154) :
    ∃ h : ℕ, h^5 ≤ x^3 ∧ 6 ≤ (shortSet x h).card := by
  interval_cases x
  · refine ⟨19,by norm_num,?_⟩
    let F : Finset ℕ := {141,142,143,145,146,149}
    have hsub : F ⊆ shortSet 140 19 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨11,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨5,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨19,by norm_num,?_⟩
    let F : Finset ℕ := {141,142,143,145,146,149}
    have hsub : F ⊆ shortSet 141 19 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨11,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨5,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨19,by norm_num,?_⟩
    let F : Finset ℕ := {142,143,145,146,149,151}
    have hsub : F ⊆ shortSet 142 19 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨11,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨5,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨19,by norm_num,?_⟩
    let F : Finset ℕ := {143,145,146,149,151,155}
    have hsub : F ⊆ shortSet 143 19 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inr ⟨11,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨5,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨5,by norm_num,by norm_num,by norm_num,by norm_num⟩
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨19,by norm_num,?_⟩
    let F : Finset ℕ := {145,146,149,151,155,157}
    have hsub : F ⊆ shortSet 144 19 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inr ⟨5,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨5,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨19,by norm_num,?_⟩
    let F : Finset ℕ := {145,146,149,151,155,157}
    have hsub : F ⊆ shortSet 145 19 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inr ⟨5,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨5,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨19,by norm_num,?_⟩
    let F : Finset ℕ := {146,149,151,155,157,158}
    have hsub : F ⊆ shortSet 146 19 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨5,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨19,by norm_num,?_⟩
    let F : Finset ℕ := {149,151,155,157,158,159}
    have hsub : F ⊆ shortSet 147 19 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨5,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨20,by norm_num,?_⟩
    let F : Finset ℕ := {149,151,155,157,158,159}
    have hsub : F ⊆ shortSet 148 20 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨5,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨20,by norm_num,?_⟩
    let F : Finset ℕ := {149,151,155,157,158,159}
    have hsub : F ⊆ shortSet 149 20 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨5,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨20,by norm_num,?_⟩
    let F : Finset ℕ := {151,155,157,158,159,161}
    have hsub : F ⊆ shortSet 150 20 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨5,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨7,by norm_num,by norm_num,by norm_num,by norm_num⟩
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨20,by norm_num,?_⟩
    let F : Finset ℕ := {151,155,157,158,159,161}
    have hsub : F ⊆ shortSet 151 20 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨5,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨7,by norm_num,by norm_num,by norm_num,by norm_num⟩
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨20,by norm_num,?_⟩
    let F : Finset ℕ := {155,157,158,159,161,163}
    have hsub : F ⊆ shortSet 152 20 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inr ⟨5,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨7,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨20,by norm_num,?_⟩
    let F : Finset ℕ := {155,157,158,159,161,163}
    have hsub : F ⊆ shortSet 153 20 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inr ⟨5,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨7,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨20,by norm_num,?_⟩
    let F : Finset ℕ := {155,157,158,159,161,163}
    have hsub : F ⊆ shortSet 154 20 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inr ⟨5,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨7,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub

set_option maxHeartbeats 1200000 in
private theorem window155 (x : ℕ) (hx : 155 ≤ x) (hu : x ≤ 169) :
    ∃ h : ℕ, h^5 ≤ x^3 ∧ 6 ≤ (shortSet x h).card := by
  interval_cases x
  · refine ⟨20,by norm_num,?_⟩
    let F : Finset ℕ := {155,157,158,159,161,163}
    have hsub : F ⊆ shortSet 155 20 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inr ⟨5,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨7,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨20,by norm_num,?_⟩
    let F : Finset ℕ := {157,158,159,161,163,166}
    have hsub : F ⊆ shortSet 156 20 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨7,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨20,by norm_num,?_⟩
    let F : Finset ℕ := {157,158,159,161,163,166}
    have hsub : F ⊆ shortSet 157 20 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨7,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨20,by norm_num,?_⟩
    let F : Finset ℕ := {158,159,161,163,166,167}
    have hsub : F ⊆ shortSet 158 20 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨7,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨20,by norm_num,?_⟩
    let F : Finset ℕ := {159,161,163,166,167,169}
    have hsub : F ⊆ shortSet 159 20 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨7,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨13,by norm_num,by norm_num,by norm_num,by norm_num⟩
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨21,by norm_num,?_⟩
    let F : Finset ℕ := {161,163,166,167,169,173}
    have hsub : F ⊆ shortSet 160 21 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inr ⟨7,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨13,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨21,by norm_num,?_⟩
    let F : Finset ℕ := {161,163,166,167,169,173}
    have hsub : F ⊆ shortSet 161 21 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inr ⟨7,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨13,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨21,by norm_num,?_⟩
    let F : Finset ℕ := {163,166,167,169,173,177}
    have hsub : F ⊆ shortSet 162 21 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨13,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨21,by norm_num,?_⟩
    let F : Finset ℕ := {163,166,167,169,173,177}
    have hsub : F ⊆ shortSet 163 21 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨13,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨21,by norm_num,?_⟩
    let F : Finset ℕ := {166,167,169,173,177,178}
    have hsub : F ⊆ shortSet 164 21 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨13,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨21,by norm_num,?_⟩
    let F : Finset ℕ := {166,167,169,173,177,178}
    have hsub : F ⊆ shortSet 165 21 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨13,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨21,by norm_num,?_⟩
    let F : Finset ℕ := {166,167,169,173,177,178}
    have hsub : F ⊆ shortSet 166 21 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨13,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨21,by norm_num,?_⟩
    let F : Finset ℕ := {167,169,173,177,178,179}
    have hsub : F ⊆ shortSet 167 21 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨13,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨21,by norm_num,?_⟩
    let F : Finset ℕ := {169,173,177,178,179,181}
    have hsub : F ⊆ shortSet 168 21 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inr ⟨13,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨21,by norm_num,?_⟩
    let F : Finset ℕ := {169,173,177,178,179,181}
    have hsub : F ⊆ shortSet 169 21 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inr ⟨13,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub

set_option maxHeartbeats 1200000 in
private theorem window170 (x : ℕ) (hx : 170 ≤ x) (hu : x ≤ 184) :
    ∃ h : ℕ, h^5 ≤ x^3 ∧ 6 ≤ (shortSet x h).card := by
  interval_cases x
  · refine ⟨21,by norm_num,?_⟩
    let F : Finset ℕ := {173,177,178,179,181,183}
    have hsub : F ⊆ shortSet 170 21 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨21,by norm_num,?_⟩
    let F : Finset ℕ := {173,177,178,179,181,183}
    have hsub : F ⊆ shortSet 171 21 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨21,by norm_num,?_⟩
    let F : Finset ℕ := {173,177,178,179,181,183}
    have hsub : F ⊆ shortSet 172 21 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨22,by norm_num,?_⟩
    let F : Finset ℕ := {173,177,178,179,181,183}
    have hsub : F ⊆ shortSet 173 22 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨22,by norm_num,?_⟩
    let F : Finset ℕ := {177,178,179,181,183,185}
    have hsub : F ⊆ shortSet 174 22 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨5,by norm_num,by norm_num,by norm_num,by norm_num⟩
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨22,by norm_num,?_⟩
    let F : Finset ℕ := {177,178,179,181,183,185}
    have hsub : F ⊆ shortSet 175 22 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨5,by norm_num,by norm_num,by norm_num,by norm_num⟩
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨22,by norm_num,?_⟩
    let F : Finset ℕ := {177,178,179,181,183,185}
    have hsub : F ⊆ shortSet 176 22 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨5,by norm_num,by norm_num,by norm_num,by norm_num⟩
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨22,by norm_num,?_⟩
    let F : Finset ℕ := {177,178,179,181,183,185}
    have hsub : F ⊆ shortSet 177 22 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨5,by norm_num,by norm_num,by norm_num,by norm_num⟩
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨22,by norm_num,?_⟩
    let F : Finset ℕ := {178,179,181,183,185,187}
    have hsub : F ⊆ shortSet 178 22 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨5,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨11,by norm_num,by norm_num,by norm_num,by norm_num⟩
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨22,by norm_num,?_⟩
    let F : Finset ℕ := {179,181,183,185,187,191}
    have hsub : F ⊆ shortSet 179 22 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨5,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨11,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨22,by norm_num,?_⟩
    let F : Finset ℕ := {181,183,185,187,191,193}
    have hsub : F ⊆ shortSet 180 22 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨5,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨11,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨22,by norm_num,?_⟩
    let F : Finset ℕ := {181,183,185,187,191,193}
    have hsub : F ⊆ shortSet 181 22 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨5,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨11,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨22,by norm_num,?_⟩
    let F : Finset ℕ := {183,185,187,191,193,194}
    have hsub : F ⊆ shortSet 182 22 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨5,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨11,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨22,by norm_num,?_⟩
    let F : Finset ℕ := {183,185,187,191,193,194}
    have hsub : F ⊆ shortSet 183 22 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨5,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨11,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨22,by norm_num,?_⟩
    let F : Finset ℕ := {185,187,191,193,194,197}
    have hsub : F ⊆ shortSet 184 22 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inr ⟨5,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨11,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub

set_option maxHeartbeats 1200000 in
private theorem window185 (x : ℕ) (hx : 185 ≤ x) (hu : x ≤ 199) :
    ∃ h : ℕ, h^5 ≤ x^3 ∧ 6 ≤ (shortSet x h).card := by
  interval_cases x
  · refine ⟨22,by norm_num,?_⟩
    let F : Finset ℕ := {185,187,191,193,194,197}
    have hsub : F ⊆ shortSet 185 22 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inr ⟨5,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨11,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨22,by norm_num,?_⟩
    let F : Finset ℕ := {187,191,193,194,197,199}
    have hsub : F ⊆ shortSet 186 22 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inr ⟨11,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨23,by norm_num,?_⟩
    let F : Finset ℕ := {187,191,193,194,197,199}
    have hsub : F ⊆ shortSet 187 23 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inr ⟨11,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨23,by norm_num,?_⟩
    let F : Finset ℕ := {191,193,194,197,199,201}
    have hsub : F ⊆ shortSet 188 23 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨23,by norm_num,?_⟩
    let F : Finset ℕ := {191,193,194,197,199,201}
    have hsub : F ⊆ shortSet 189 23 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨23,by norm_num,?_⟩
    let F : Finset ℕ := {191,193,194,197,199,201}
    have hsub : F ⊆ shortSet 190 23 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨23,by norm_num,?_⟩
    let F : Finset ℕ := {191,193,194,197,199,201}
    have hsub : F ⊆ shortSet 191 23 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨23,by norm_num,?_⟩
    let F : Finset ℕ := {193,194,197,199,201,202}
    have hsub : F ⊆ shortSet 192 23 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨23,by norm_num,?_⟩
    let F : Finset ℕ := {193,194,197,199,201,202}
    have hsub : F ⊆ shortSet 193 23 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨23,by norm_num,?_⟩
    let F : Finset ℕ := {194,197,199,201,202,203}
    have hsub : F ⊆ shortSet 194 23 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨7,by norm_num,by norm_num,by norm_num,by norm_num⟩
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨23,by norm_num,?_⟩
    let F : Finset ℕ := {197,199,201,202,203,205}
    have hsub : F ⊆ shortSet 195 23 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨7,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨5,by norm_num,by norm_num,by norm_num,by norm_num⟩
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨23,by norm_num,?_⟩
    let F : Finset ℕ := {197,199,201,202,203,205}
    have hsub : F ⊆ shortSet 196 23 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨7,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨5,by norm_num,by norm_num,by norm_num,by norm_num⟩
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨23,by norm_num,?_⟩
    let F : Finset ℕ := {197,199,201,202,203,205}
    have hsub : F ⊆ shortSet 197 23 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨7,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨5,by norm_num,by norm_num,by norm_num,by norm_num⟩
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨23,by norm_num,?_⟩
    let F : Finset ℕ := {199,201,202,203,205,206}
    have hsub : F ⊆ shortSet 198 23 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨7,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨5,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub
  · refine ⟨23,by norm_num,?_⟩
    let F : Finset ℕ := {199,201,202,203,205,206}
    have hsub : F ⊆ shortSet 199 23 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨7,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨5,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub

set_option maxHeartbeats 1200000 in
private theorem window200 (x : ℕ) (hx : 200 ≤ x) (hu : x ≤ 200) :
    ∃ h : ℕ, h^5 ≤ x^3 ∧ 6 ≤ (shortSet x h).card := by
  interval_cases x
  · refine ⟨24,by norm_num,?_⟩
    let F : Finset ℕ := {201,202,203,205,206,209}
    have hsub : F ⊆ shortSet 200 24 := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num,?_⟩
      · exact Or.inr ⟨3,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨7,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨5,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨2,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact Or.inr ⟨11,by norm_num,by norm_num,by norm_num,by norm_num⟩
    have hc : F.card = 6 := by decide +kernel
    rw [← hc]
    exact Finset.card_le_card hsub

private theorem rankWindow (x : ℕ) (hl : 50 ≤ x) (hu : x ≤ 200) :
    ∃ h : ℕ, h^5 ≤ x^3 ∧ 6 ≤ (shortSet x h).card := by
  by_cases hb : x ≤ 64
  · exact window50 x (by omega) (by omega)
  by_cases hb : x ≤ 79
  · exact window65 x (by omega) (by omega)
  by_cases hb : x ≤ 94
  · exact window80 x (by omega) (by omega)
  by_cases hb : x ≤ 109
  · exact window95 x (by omega) (by omega)
  by_cases hb : x ≤ 124
  · exact window110 x (by omega) (by omega)
  by_cases hb : x ≤ 139
  · exact window125 x (by omega) (by omega)
  by_cases hb : x ≤ 154
  · exact window140 x (by omega) (by omega)
  by_cases hb : x ≤ 169
  · exact window155 x (by omega) (by omega)
  by_cases hb : x ≤ 184
  · exact window170 x (by omega) (by omega)
  by_cases hb : x ≤ 199
  · exact window185 x (by omega) (by omega)
  exact window200 x (by omega) (by omega)

theorem target_bound : target_pred (6 : ℝ) := by
  intro x hx h hh hhpow
  obtain ⟨_,h₁⟩ := hhpow
  obtain ⟨hx₀,hx₁⟩ := Finset.mem_Icc.mp hx
  obtain ⟨j,hj,hcard⟩ := rankWindow x hx₀ hx₁
  have hjh : j ≤ h := by
    by_contra! hg
    have ht : (h+1)^5 ≤ j^5 := Nat.pow_le_pow_left (by omega) _
    omega
  have hh1 : shortSet x j ⊆ shortSet x h := by
    apply Finset.filter_subset_filter
    exact Finset.Icc_subset_Icc le_rfl (Nat.add_le_add_left hjh _)
  change (6 : ℝ) ≤ ((shortSet x h).card : ℝ)
  exact (Nat.cast_le (α := ℝ)).2 (hcard.trans (Finset.card_le_card hh1))
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
