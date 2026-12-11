import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Factors
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases

open Classical

namespace SharpBounds

/-- Minimum P₂ Almost-Prime Count in Half-Legendre Windows [n², n² + n] for 2 ≤ n ≤ 50 (`min_{2 <= n <= 50} |{n^2 <= m <= n^2 + n : Omega(m) <= 2}| >= C  (1 -> sharp 2)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ n ∈ Finset.Icc 2 50, C ≤ ((((Finset.Icc (n ^ 2) (n ^ 2 + n)).filter (fun m => Nat.Prime m ∨ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p * q = m))).card : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
private theorem explicitFilterMember (s : Finset ℕ) (P : ℕ → Prop)
    (d : DecidablePred P) (n : ℕ) (h : n ∈ s ∧ P n) : n ∈ @Finset.filter ℕ P d s :=
  (@Finset.mem_filter ℕ P d s n).mpr h

set_option maxHeartbeats 800000 in
theorem target_bound : target_pred (2 : ℝ) := by
  intro n hn
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hn
  interval_cases n
  · let F : Finset ℕ := {4,5}
    have hsub : F ⊆ (Finset.Icc 4 6).filter (fun m => Nat.Prime m ∨ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p*q=m) := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num, ?_⟩
      · exact Or.inr ⟨2, 2, by norm_num, by norm_num, by norm_num⟩
      · exact Or.inl (by norm_num)
    have h := Finset.card_le_card hsub
    have hc : F.card = 2 := by decide
    rw [hc] at h
    exact (Nat.cast_le (α := ℝ)).2 h
  · let F : Finset ℕ := {9,10}
    have hsub : F ⊆ (Finset.Icc 9 12).filter (fun m => Nat.Prime m ∨ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p*q=m) := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num, ?_⟩
      · exact Or.inr ⟨3, 3, by norm_num, by norm_num, by norm_num⟩
      · exact Or.inr ⟨2, 5, by norm_num, by norm_num, by norm_num⟩
    have h := Finset.card_le_card hsub
    have hc : F.card = 2 := by decide
    rw [hc] at h
    exact (Nat.cast_le (α := ℝ)).2 h
  · let F : Finset ℕ := {17,19}
    have hsub : F ⊆ (Finset.Icc 16 20).filter (fun m => Nat.Prime m ∨ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p*q=m) := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num, ?_⟩
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
    have h := Finset.card_le_card hsub
    have hc : F.card = 2 := by decide
    rw [hc] at h
    exact (Nat.cast_le (α := ℝ)).2 h
  · let F : Finset ℕ := {25,26}
    have hsub : F ⊆ (Finset.Icc 25 30).filter (fun m => Nat.Prime m ∨ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p*q=m) := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num, ?_⟩
      · exact Or.inr ⟨5, 5, by norm_num, by norm_num, by norm_num⟩
      · exact Or.inr ⟨2, 13, by norm_num, by norm_num, by norm_num⟩
    have h := Finset.card_le_card hsub
    have hc : F.card = 2 := by decide
    rw [hc] at h
    exact (Nat.cast_le (α := ℝ)).2 h
  · let F : Finset ℕ := {37,38}
    have hsub : F ⊆ (Finset.Icc 36 42).filter (fun m => Nat.Prime m ∨ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p*q=m) := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num, ?_⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨2, 19, by norm_num, by norm_num, by norm_num⟩
    have h := Finset.card_le_card hsub
    have hc : F.card = 2 := by decide
    rw [hc] at h
    exact (Nat.cast_le (α := ℝ)).2 h
  · let F : Finset ℕ := {49,51}
    have hsub : F ⊆ (Finset.Icc 49 56).filter (fun m => Nat.Prime m ∨ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p*q=m) := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num, ?_⟩
      · exact Or.inr ⟨7, 7, by norm_num, by norm_num, by norm_num⟩
      · exact Or.inr ⟨3, 17, by norm_num, by norm_num, by norm_num⟩
    have h := Finset.card_le_card hsub
    have hc : F.card = 2 := by decide
    rw [hc] at h
    exact (Nat.cast_le (α := ℝ)).2 h
  · let F : Finset ℕ := {65,67}
    have hsub : F ⊆ (Finset.Icc 64 72).filter (fun m => Nat.Prime m ∨ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p*q=m) := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num, ?_⟩
      · exact Or.inr ⟨5, 13, by norm_num, by norm_num, by norm_num⟩
      · exact Or.inl (by norm_num)
    have h := Finset.card_le_card hsub
    have hc : F.card = 2 := by decide
    rw [hc] at h
    exact (Nat.cast_le (α := ℝ)).2 h
  · let F : Finset ℕ := {82,83}
    have hsub : F ⊆ (Finset.Icc 81 90).filter (fun m => Nat.Prime m ∨ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p*q=m) := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num, ?_⟩
      · exact Or.inr ⟨2, 41, by norm_num, by norm_num, by norm_num⟩
      · exact Or.inl (by norm_num)
    have h := Finset.card_le_card hsub
    have hc : F.card = 2 := by decide
    rw [hc] at h
    exact (Nat.cast_le (α := ℝ)).2 h
  · let F : Finset ℕ := {101,103}
    have hsub : F ⊆ (Finset.Icc 100 110).filter (fun m => Nat.Prime m ∨ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p*q=m) := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num, ?_⟩
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
    have h := Finset.card_le_card hsub
    have hc : F.card = 2 := by decide
    rw [hc] at h
    exact (Nat.cast_le (α := ℝ)).2 h
  · let F : Finset ℕ := {121,122}
    have hsub : F ⊆ (Finset.Icc 121 132).filter (fun m => Nat.Prime m ∨ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p*q=m) := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num, ?_⟩
      · exact Or.inr ⟨11, 11, by norm_num, by norm_num, by norm_num⟩
      · exact Or.inr ⟨2, 61, by norm_num, by norm_num, by norm_num⟩
    have h := Finset.card_le_card hsub
    have hc : F.card = 2 := by decide
    rw [hc] at h
    exact (Nat.cast_le (α := ℝ)).2 h
  · let F : Finset ℕ := {145,146}
    have hsub : F ⊆ (Finset.Icc 144 156).filter (fun m => Nat.Prime m ∨ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p*q=m) := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num, ?_⟩
      · exact Or.inr ⟨5, 29, by norm_num, by norm_num, by norm_num⟩
      · exact Or.inr ⟨2, 73, by norm_num, by norm_num, by norm_num⟩
    have h := Finset.card_le_card hsub
    have hc : F.card = 2 := by decide
    rw [hc] at h
    exact (Nat.cast_le (α := ℝ)).2 h
  · let F : Finset ℕ := {169,173}
    have hsub : F ⊆ (Finset.Icc 169 182).filter (fun m => Nat.Prime m ∨ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p*q=m) := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num, ?_⟩
      · exact Or.inr ⟨13, 13, by norm_num, by norm_num, by norm_num⟩
      · exact Or.inl (by norm_num)
    have h := Finset.card_le_card hsub
    have hc : F.card = 2 := by decide
    rw [hc] at h
    exact (Nat.cast_le (α := ℝ)).2 h
  · let F : Finset ℕ := {197,199}
    have hsub : F ⊆ (Finset.Icc 196 210).filter (fun m => Nat.Prime m ∨ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p*q=m) := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num, ?_⟩
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
    have h := Finset.card_le_card hsub
    have hc : F.card = 2 := by decide
    rw [hc] at h
    exact (Nat.cast_le (α := ℝ)).2 h
  · let F : Finset ℕ := {226,227}
    have hsub : F ⊆ (Finset.Icc 225 240).filter (fun m => Nat.Prime m ∨ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p*q=m) := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num, ?_⟩
      · exact Or.inr ⟨2, 113, by norm_num, by norm_num, by norm_num⟩
      · exact Or.inl (by norm_num)
    have h := Finset.card_le_card hsub
    have hc : F.card = 2 := by decide
    rw [hc] at h
    exact (Nat.cast_le (α := ℝ)).2 h
  · let F : Finset ℕ := {257,259}
    have hsub : F ⊆ (Finset.Icc 256 272).filter (fun m => Nat.Prime m ∨ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p*q=m) := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num, ?_⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨7, 37, by norm_num, by norm_num, by norm_num⟩
    have h := Finset.card_le_card hsub
    have hc : F.card = 2 := by decide
    rw [hc] at h
    exact (Nat.cast_le (α := ℝ)).2 h
  · let F : Finset ℕ := {289,291}
    have hsub : F ⊆ (Finset.Icc 289 306).filter (fun m => Nat.Prime m ∨ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p*q=m) := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num, ?_⟩
      · exact Or.inr ⟨17, 17, by norm_num, by norm_num, by norm_num⟩
      · exact Or.inr ⟨3, 97, by norm_num, by norm_num, by norm_num⟩
    have h := Finset.card_le_card hsub
    have hc : F.card = 2 := by decide
    rw [hc] at h
    exact (Nat.cast_le (α := ℝ)).2 h
  · let F : Finset ℕ := {326,327}
    have hsub : F ⊆ (Finset.Icc 324 342).filter (fun m => Nat.Prime m ∨ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p*q=m) := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num, ?_⟩
      · exact Or.inr ⟨2, 163, by norm_num, by norm_num, by norm_num⟩
      · exact Or.inr ⟨3, 109, by norm_num, by norm_num, by norm_num⟩
    have h := Finset.card_le_card hsub
    have hc : F.card = 2 := by decide
    rw [hc] at h
    exact (Nat.cast_le (α := ℝ)).2 h
  · let F : Finset ℕ := {361,362}
    have hsub : F ⊆ (Finset.Icc 361 380).filter (fun m => Nat.Prime m ∨ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p*q=m) := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num, ?_⟩
      · exact Or.inr ⟨19, 19, by norm_num, by norm_num, by norm_num⟩
      · exact Or.inr ⟨2, 181, by norm_num, by norm_num, by norm_num⟩
    have h := Finset.card_le_card hsub
    have hc : F.card = 2 := by decide
    rw [hc] at h
    exact (Nat.cast_le (α := ℝ)).2 h
  · let F : Finset ℕ := {401,403}
    have hsub : F ⊆ (Finset.Icc 400 420).filter (fun m => Nat.Prime m ∨ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p*q=m) := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num, ?_⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨13, 31, by norm_num, by norm_num, by norm_num⟩
    have h := Finset.card_le_card hsub
    have hc : F.card = 2 := by decide
    rw [hc] at h
    exact (Nat.cast_le (α := ℝ)).2 h
  · let F : Finset ℕ := {443,445}
    have hsub : F ⊆ (Finset.Icc 441 462).filter (fun m => Nat.Prime m ∨ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p*q=m) := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num, ?_⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨5, 89, by norm_num, by norm_num, by norm_num⟩
    have h := Finset.card_le_card hsub
    have hc : F.card = 2 := by decide
    rw [hc] at h
    exact (Nat.cast_le (α := ℝ)).2 h
  · let F : Finset ℕ := {485,487}
    have hsub : F ⊆ (Finset.Icc 484 506).filter (fun m => Nat.Prime m ∨ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p*q=m) := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num, ?_⟩
      · exact Or.inr ⟨5, 97, by norm_num, by norm_num, by norm_num⟩
      · exact Or.inl (by norm_num)
    have h := Finset.card_le_card hsub
    have hc : F.card = 2 := by decide
    rw [hc] at h
    exact (Nat.cast_le (α := ℝ)).2 h
  · let F : Finset ℕ := {529,533}
    have hsub : F ⊆ (Finset.Icc 529 552).filter (fun m => Nat.Prime m ∨ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p*q=m) := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num, ?_⟩
      · exact Or.inr ⟨23, 23, by norm_num, by norm_num, by norm_num⟩
      · exact Or.inr ⟨13, 41, by norm_num, by norm_num, by norm_num⟩
    have h := Finset.card_le_card hsub
    have hc : F.card = 2 := by decide
    rw [hc] at h
    exact (Nat.cast_le (α := ℝ)).2 h
  · let F : Finset ℕ := {577,579}
    have hsub : F ⊆ (Finset.Icc 576 600).filter (fun m => Nat.Prime m ∨ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p*q=m) := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num, ?_⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨3, 193, by norm_num, by norm_num, by norm_num⟩
    have h := Finset.card_le_card hsub
    have hc : F.card = 2 := by decide
    rw [hc] at h
    exact (Nat.cast_le (α := ℝ)).2 h
  · let F : Finset ℕ := {626,629}
    have hsub : F ⊆ (Finset.Icc 625 650).filter (fun m => Nat.Prime m ∨ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p*q=m) := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num, ?_⟩
      · exact Or.inr ⟨2, 313, by norm_num, by norm_num, by norm_num⟩
      · exact Or.inr ⟨17, 37, by norm_num, by norm_num, by norm_num⟩
    have h := Finset.card_le_card hsub
    have hc : F.card = 2 := by decide
    rw [hc] at h
    exact (Nat.cast_le (α := ℝ)).2 h
  · let F : Finset ℕ := {677,679}
    have hsub : F ⊆ (Finset.Icc 676 702).filter (fun m => Nat.Prime m ∨ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p*q=m) := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num, ?_⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨7, 97, by norm_num, by norm_num, by norm_num⟩
    have h := Finset.card_le_card hsub
    have hc : F.card = 2 := by decide
    rw [hc] at h
    exact (Nat.cast_le (α := ℝ)).2 h
  · let F : Finset ℕ := {731,733}
    have hsub : F ⊆ (Finset.Icc 729 756).filter (fun m => Nat.Prime m ∨ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p*q=m) := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num, ?_⟩
      · exact Or.inr ⟨17, 43, by norm_num, by norm_num, by norm_num⟩
      · exact Or.inl (by norm_num)
    have h := Finset.card_le_card hsub
    have hc : F.card = 2 := by decide
    rw [hc] at h
    exact (Nat.cast_le (α := ℝ)).2 h
  · let F : Finset ℕ := {785,787}
    have hsub : F ⊆ (Finset.Icc 784 812).filter (fun m => Nat.Prime m ∨ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p*q=m) := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num, ?_⟩
      · exact Or.inr ⟨5, 157, by norm_num, by norm_num, by norm_num⟩
      · exact Or.inl (by norm_num)
    have h := Finset.card_le_card hsub
    have hc : F.card = 2 := by decide
    rw [hc] at h
    exact (Nat.cast_le (α := ℝ)).2 h
  · let F : Finset ℕ := {841,842}
    have hsub : F ⊆ (Finset.Icc 841 870).filter (fun m => Nat.Prime m ∨ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p*q=m) := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num, ?_⟩
      · exact Or.inr ⟨29, 29, by norm_num, by norm_num, by norm_num⟩
      · exact Or.inr ⟨2, 421, by norm_num, by norm_num, by norm_num⟩
    have h := Finset.card_le_card hsub
    have hc : F.card = 2 := by decide
    rw [hc] at h
    exact (Nat.cast_le (α := ℝ)).2 h
  · let F : Finset ℕ := {901,905}
    have hsub : F ⊆ (Finset.Icc 900 930).filter (fun m => Nat.Prime m ∨ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p*q=m) := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num, ?_⟩
      · exact Or.inr ⟨17, 53, by norm_num, by norm_num, by norm_num⟩
      · exact Or.inr ⟨5, 181, by norm_num, by norm_num, by norm_num⟩
    have h := Finset.card_le_card hsub
    have hc : F.card = 2 := by decide
    rw [hc] at h
    exact (Nat.cast_le (α := ℝ)).2 h
  · let F : Finset ℕ := {961,965}
    have hsub : F ⊆ (Finset.Icc 961 992).filter (fun m => Nat.Prime m ∨ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p*q=m) := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num, ?_⟩
      · exact Or.inr ⟨31, 31, by norm_num, by norm_num, by norm_num⟩
      · exact Or.inr ⟨5, 193, by norm_num, by norm_num, by norm_num⟩
    have h := Finset.card_le_card hsub
    have hc : F.card = 2 := by decide
    rw [hc] at h
    exact (Nat.cast_le (α := ℝ)).2 h
  · let F : Finset ℕ := {1027,1031}
    have hsub : F ⊆ (Finset.Icc 1024 1056).filter (fun m => Nat.Prime m ∨ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p*q=m) := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num, ?_⟩
      · exact Or.inr ⟨13, 79, by norm_num, by norm_num, by norm_num⟩
      · exact Or.inl (by norm_num)
    have h := Finset.card_le_card hsub
    have hc : F.card = 2 := by decide
    rw [hc] at h
    exact (Nat.cast_le (α := ℝ)).2 h
  · let F : Finset ℕ := {1091,1093}
    have hsub : F ⊆ (Finset.Icc 1089 1122).filter (fun m => Nat.Prime m ∨ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p*q=m) := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num, ?_⟩
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
    have h := Finset.card_le_card hsub
    have hc : F.card = 2 := by decide
    rw [hc] at h
    exact (Nat.cast_le (α := ℝ)).2 h
  · let F : Finset ℕ := {1157,1159}
    have hsub : F ⊆ (Finset.Icc 1156 1190).filter (fun m => Nat.Prime m ∨ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p*q=m) := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num, ?_⟩
      · exact Or.inr ⟨13, 89, by norm_num, by norm_num, by norm_num⟩
      · exact Or.inr ⟨19, 61, by norm_num, by norm_num, by norm_num⟩
    have h := Finset.card_le_card hsub
    have hc : F.card = 2 := by decide
    rw [hc] at h
    exact (Nat.cast_le (α := ℝ)).2 h
  · let F : Finset ℕ := {1226,1227}
    have hsub : F ⊆ (Finset.Icc 1225 1260).filter (fun m => Nat.Prime m ∨ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p*q=m) := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num, ?_⟩
      · exact Or.inr ⟨2, 613, by norm_num, by norm_num, by norm_num⟩
      · exact Or.inr ⟨3, 409, by norm_num, by norm_num, by norm_num⟩
    have h := Finset.card_le_card hsub
    have hc : F.card = 2 := by decide
    rw [hc] at h
    exact (Nat.cast_le (α := ℝ)).2 h
  · let F : Finset ℕ := {1297,1299}
    have hsub : F ⊆ (Finset.Icc 1296 1332).filter (fun m => Nat.Prime m ∨ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p*q=m) := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num, ?_⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨3, 433, by norm_num, by norm_num, by norm_num⟩
    have h := Finset.card_le_card hsub
    have hc : F.card = 2 := by decide
    rw [hc] at h
    exact (Nat.cast_le (α := ℝ)).2 h
  · let F : Finset ℕ := {1369,1371}
    have hsub : F ⊆ (Finset.Icc 1369 1406).filter (fun m => Nat.Prime m ∨ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p*q=m) := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num, ?_⟩
      · exact Or.inr ⟨37, 37, by norm_num, by norm_num, by norm_num⟩
      · exact Or.inr ⟨3, 457, by norm_num, by norm_num, by norm_num⟩
    have h := Finset.card_le_card hsub
    have hc : F.card = 2 := by decide
    rw [hc] at h
    exact (Nat.cast_le (α := ℝ)).2 h
  · let F : Finset ℕ := {1447,1451}
    have hsub : F ⊆ (Finset.Icc 1444 1482).filter (fun m => Nat.Prime m ∨ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p*q=m) := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num, ?_⟩
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
    have h := Finset.card_le_card hsub
    have hc : F.card = 2 := by decide
    rw [hc] at h
    exact (Nat.cast_le (α := ℝ)).2 h
  · let F : Finset ℕ := {1522,1523}
    have hsub : F ⊆ (Finset.Icc 1521 1560).filter (fun m => Nat.Prime m ∨ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p*q=m) := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num, ?_⟩
      · exact Or.inr ⟨2, 761, by norm_num, by norm_num, by norm_num⟩
      · exact Or.inl (by norm_num)
    have h := Finset.card_le_card hsub
    have hc : F.card = 2 := by decide
    rw [hc] at h
    exact (Nat.cast_le (α := ℝ)).2 h
  · let F : Finset ℕ := {1601,1603}
    have hsub : F ⊆ (Finset.Icc 1600 1640).filter (fun m => Nat.Prime m ∨ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p*q=m) := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num, ?_⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨7, 229, by norm_num, by norm_num, by norm_num⟩
    have h := Finset.card_le_card hsub
    have hc : F.card = 2 := by decide
    rw [hc] at h
    exact (Nat.cast_le (α := ℝ)).2 h
  · let F : Finset ℕ := {1681,1685}
    have hsub : F ⊆ (Finset.Icc 1681 1722).filter (fun m => Nat.Prime m ∨ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p*q=m) := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num, ?_⟩
      · exact Or.inr ⟨41, 41, by norm_num, by norm_num, by norm_num⟩
      · exact Or.inr ⟨5, 337, by norm_num, by norm_num, by norm_num⟩
    have h := Finset.card_le_card hsub
    have hc : F.card = 2 := by decide
    rw [hc] at h
    exact (Nat.cast_le (α := ℝ)).2 h
  · let F : Finset ℕ := {1765,1766}
    have hsub : F ⊆ (Finset.Icc 1764 1806).filter (fun m => Nat.Prime m ∨ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p*q=m) := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num, ?_⟩
      · exact Or.inr ⟨5, 353, by norm_num, by norm_num, by norm_num⟩
      · exact Or.inr ⟨2, 883, by norm_num, by norm_num, by norm_num⟩
    have h := Finset.card_le_card hsub
    have hc : F.card = 2 := by decide
    rw [hc] at h
    exact (Nat.cast_le (α := ℝ)).2 h
  · let F : Finset ℕ := {1849,1851}
    have hsub : F ⊆ (Finset.Icc 1849 1892).filter (fun m => Nat.Prime m ∨ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p*q=m) := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num, ?_⟩
      · exact Or.inr ⟨43, 43, by norm_num, by norm_num, by norm_num⟩
      · exact Or.inr ⟨3, 617, by norm_num, by norm_num, by norm_num⟩
    have h := Finset.card_le_card hsub
    have hc : F.card = 2 := by decide
    rw [hc] at h
    exact (Nat.cast_le (α := ℝ)).2 h
  · let F : Finset ℕ := {1937,1939}
    have hsub : F ⊆ (Finset.Icc 1936 1980).filter (fun m => Nat.Prime m ∨ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p*q=m) := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num, ?_⟩
      · exact Or.inr ⟨13, 149, by norm_num, by norm_num, by norm_num⟩
      · exact Or.inr ⟨7, 277, by norm_num, by norm_num, by norm_num⟩
    have h := Finset.card_le_card hsub
    have hc : F.card = 2 := by decide
    rw [hc] at h
    exact (Nat.cast_le (α := ℝ)).2 h
  · let F : Finset ℕ := {2026,2027}
    have hsub : F ⊆ (Finset.Icc 2025 2070).filter (fun m => Nat.Prime m ∨ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p*q=m) := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num, ?_⟩
      · exact Or.inr ⟨2, 1013, by norm_num, by norm_num, by norm_num⟩
      · exact Or.inl (by norm_num)
    have h := Finset.card_le_card hsub
    have hc : F.card = 2 := by decide
    rw [hc] at h
    exact (Nat.cast_le (α := ℝ)).2 h
  · let F : Finset ℕ := {2117,2119}
    have hsub : F ⊆ (Finset.Icc 2116 2162).filter (fun m => Nat.Prime m ∨ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p*q=m) := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num, ?_⟩
      · exact Or.inr ⟨29, 73, by norm_num, by norm_num, by norm_num⟩
      · exact Or.inr ⟨13, 163, by norm_num, by norm_num, by norm_num⟩
    have h := Finset.card_le_card hsub
    have hc : F.card = 2 := by decide
    rw [hc] at h
    exact (Nat.cast_le (α := ℝ)).2 h
  · let F : Finset ℕ := {2209,2213}
    have hsub : F ⊆ (Finset.Icc 2209 2256).filter (fun m => Nat.Prime m ∨ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p*q=m) := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num, ?_⟩
      · exact Or.inr ⟨47, 47, by norm_num, by norm_num, by norm_num⟩
      · exact Or.inl (by norm_num)
    have h := Finset.card_le_card hsub
    have hc : F.card = 2 := by decide
    rw [hc] at h
    exact (Nat.cast_le (α := ℝ)).2 h
  · let F : Finset ℕ := {2305,2306}
    have hsub : F ⊆ (Finset.Icc 2304 2352).filter (fun m => Nat.Prime m ∨ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p*q=m) := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num, ?_⟩
      · exact Or.inr ⟨5, 461, by norm_num, by norm_num, by norm_num⟩
      · exact Or.inr ⟨2, 1153, by norm_num, by norm_num, by norm_num⟩
    have h := Finset.card_le_card hsub
    have hc : F.card = 2 := by decide
    rw [hc] at h
    exact (Nat.cast_le (α := ℝ)).2 h
  · let F : Finset ℕ := {2402,2407}
    have hsub : F ⊆ (Finset.Icc 2401 2450).filter (fun m => Nat.Prime m ∨ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p*q=m) := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num, ?_⟩
      · exact Or.inr ⟨2, 1201, by norm_num, by norm_num, by norm_num⟩
      · exact Or.inr ⟨29, 83, by norm_num, by norm_num, by norm_num⟩
    have h := Finset.card_le_card hsub
    have hc : F.card = 2 := by decide
    rw [hc] at h
    exact (Nat.cast_le (α := ℝ)).2 h
  · let F : Finset ℕ := {2501,2503}
    have hsub : F ⊆ (Finset.Icc 2500 2550).filter (fun m => Nat.Prime m ∨ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p*q=m) := by
      intro m hm
      simp [F] at hm
      rcases hm with rfl | rfl
      all_goals apply explicitFilterMember
      all_goals refine ⟨by norm_num, ?_⟩
      · exact Or.inr ⟨41, 61, by norm_num, by norm_num, by norm_num⟩
      · exact Or.inl (by norm_num)
    have h := Finset.card_le_card hsub
    have hc : F.card = 2 := by decide
    rw [hc] at h
    exact (Nat.cast_le (α := ℝ)).2 h
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
