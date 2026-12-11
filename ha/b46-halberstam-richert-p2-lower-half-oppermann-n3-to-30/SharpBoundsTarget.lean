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

/-- Almost-Prime P₂ Count Floor min_{3≤n≤30} #{n² < m < n² + n : Ω(m) ≤ 2} ≥ C (Halberstam–Richert √x Window) (`min_{3 <= n <= 30} |{n^2 < m < n^2 + n : m prime or m = p*q}| >= C  (1 -> sharp 3 at n = 3: {10, 11})`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ n ∈ Finset.Icc 2 30, C ≤ ((((Finset.Icc (n ^ 2 + 1) (n ^ 2 + n - 1)).filter (fun m => Nat.Prime m ∨ ∃ p ∈ Finset.Icc 2 m, ∃ q ∈ Finset.Icc p m, Nat.Prime p ∧ Nat.Prime q ∧ p * q = m)).card : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
private theorem explicitFilterMember (s : Finset ℕ) (P : ℕ → Prop)
    (d : DecidablePred P) (n : ℕ) (h : n ∈ s ∧ P n) : n ∈ @Finset.filter ℕ P d s :=
  (@Finset.mem_filter ℕ P d s n).mpr h

set_option maxHeartbeats 800000 in
theorem target_bound : target_pred (1 : ℝ) := by
  intro n hn
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hn
  interval_cases n
  · let F : Finset ℕ := {5}
    have hsub : F ⊆ (Finset.Icc 5 5).filter (fun m => Nat.Prime m ∨ ∃ p ∈ Finset.Icc 2 m, ∃ q ∈ Finset.Icc p m, Nat.Prime p ∧ Nat.Prime q ∧ p*q=m) := by
      intro m hm
      have he := Finset.mem_singleton.mp hm
      subst m
      apply explicitFilterMember
      refine ⟨by norm_num, ?_⟩
      exact Or.inl (by norm_num)
    have h := Finset.card_le_card hsub
    have hc : F.card = 1 := by decide
    rw [hc] at h
    exact (Nat.cast_le (α := ℝ)).2 h
  · let F : Finset ℕ := {10}
    have hsub : F ⊆ (Finset.Icc 10 11).filter (fun m => Nat.Prime m ∨ ∃ p ∈ Finset.Icc 2 m, ∃ q ∈ Finset.Icc p m, Nat.Prime p ∧ Nat.Prime q ∧ p*q=m) := by
      intro m hm
      have he := Finset.mem_singleton.mp hm
      subst m
      apply explicitFilterMember
      refine ⟨by norm_num, ?_⟩
      exact Or.inr ⟨2, by norm_num, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
    have h := Finset.card_le_card hsub
    have hc : F.card = 1 := by decide
    rw [hc] at h
    exact (Nat.cast_le (α := ℝ)).2 h
  · let F : Finset ℕ := {17}
    have hsub : F ⊆ (Finset.Icc 17 19).filter (fun m => Nat.Prime m ∨ ∃ p ∈ Finset.Icc 2 m, ∃ q ∈ Finset.Icc p m, Nat.Prime p ∧ Nat.Prime q ∧ p*q=m) := by
      intro m hm
      have he := Finset.mem_singleton.mp hm
      subst m
      apply explicitFilterMember
      refine ⟨by norm_num, ?_⟩
      exact Or.inl (by norm_num)
    have h := Finset.card_le_card hsub
    have hc : F.card = 1 := by decide
    rw [hc] at h
    exact (Nat.cast_le (α := ℝ)).2 h
  · let F : Finset ℕ := {26}
    have hsub : F ⊆ (Finset.Icc 26 29).filter (fun m => Nat.Prime m ∨ ∃ p ∈ Finset.Icc 2 m, ∃ q ∈ Finset.Icc p m, Nat.Prime p ∧ Nat.Prime q ∧ p*q=m) := by
      intro m hm
      have he := Finset.mem_singleton.mp hm
      subst m
      apply explicitFilterMember
      refine ⟨by norm_num, ?_⟩
      exact Or.inr ⟨2, by norm_num, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
    have h := Finset.card_le_card hsub
    have hc : F.card = 1 := by decide
    rw [hc] at h
    exact (Nat.cast_le (α := ℝ)).2 h
  · let F : Finset ℕ := {37}
    have hsub : F ⊆ (Finset.Icc 37 41).filter (fun m => Nat.Prime m ∨ ∃ p ∈ Finset.Icc 2 m, ∃ q ∈ Finset.Icc p m, Nat.Prime p ∧ Nat.Prime q ∧ p*q=m) := by
      intro m hm
      have he := Finset.mem_singleton.mp hm
      subst m
      apply explicitFilterMember
      refine ⟨by norm_num, ?_⟩
      exact Or.inl (by norm_num)
    have h := Finset.card_le_card hsub
    have hc : F.card = 1 := by decide
    rw [hc] at h
    exact (Nat.cast_le (α := ℝ)).2 h
  · let F : Finset ℕ := {51}
    have hsub : F ⊆ (Finset.Icc 50 55).filter (fun m => Nat.Prime m ∨ ∃ p ∈ Finset.Icc 2 m, ∃ q ∈ Finset.Icc p m, Nat.Prime p ∧ Nat.Prime q ∧ p*q=m) := by
      intro m hm
      have he := Finset.mem_singleton.mp hm
      subst m
      apply explicitFilterMember
      refine ⟨by norm_num, ?_⟩
      exact Or.inr ⟨3, by norm_num, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
    have h := Finset.card_le_card hsub
    have hc : F.card = 1 := by decide
    rw [hc] at h
    exact (Nat.cast_le (α := ℝ)).2 h
  · let F : Finset ℕ := {65}
    have hsub : F ⊆ (Finset.Icc 65 71).filter (fun m => Nat.Prime m ∨ ∃ p ∈ Finset.Icc 2 m, ∃ q ∈ Finset.Icc p m, Nat.Prime p ∧ Nat.Prime q ∧ p*q=m) := by
      intro m hm
      have he := Finset.mem_singleton.mp hm
      subst m
      apply explicitFilterMember
      refine ⟨by norm_num, ?_⟩
      exact Or.inr ⟨5, by norm_num, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
    have h := Finset.card_le_card hsub
    have hc : F.card = 1 := by decide
    rw [hc] at h
    exact (Nat.cast_le (α := ℝ)).2 h
  · let F : Finset ℕ := {82}
    have hsub : F ⊆ (Finset.Icc 82 89).filter (fun m => Nat.Prime m ∨ ∃ p ∈ Finset.Icc 2 m, ∃ q ∈ Finset.Icc p m, Nat.Prime p ∧ Nat.Prime q ∧ p*q=m) := by
      intro m hm
      have he := Finset.mem_singleton.mp hm
      subst m
      apply explicitFilterMember
      refine ⟨by norm_num, ?_⟩
      exact Or.inr ⟨2, by norm_num, 41, by norm_num, by norm_num, by norm_num, by norm_num⟩
    have h := Finset.card_le_card hsub
    have hc : F.card = 1 := by decide
    rw [hc] at h
    exact (Nat.cast_le (α := ℝ)).2 h
  · let F : Finset ℕ := {101}
    have hsub : F ⊆ (Finset.Icc 101 109).filter (fun m => Nat.Prime m ∨ ∃ p ∈ Finset.Icc 2 m, ∃ q ∈ Finset.Icc p m, Nat.Prime p ∧ Nat.Prime q ∧ p*q=m) := by
      intro m hm
      have he := Finset.mem_singleton.mp hm
      subst m
      apply explicitFilterMember
      refine ⟨by norm_num, ?_⟩
      exact Or.inl (by norm_num)
    have h := Finset.card_le_card hsub
    have hc : F.card = 1 := by decide
    rw [hc] at h
    exact (Nat.cast_le (α := ℝ)).2 h
  · let F : Finset ℕ := {122}
    have hsub : F ⊆ (Finset.Icc 122 131).filter (fun m => Nat.Prime m ∨ ∃ p ∈ Finset.Icc 2 m, ∃ q ∈ Finset.Icc p m, Nat.Prime p ∧ Nat.Prime q ∧ p*q=m) := by
      intro m hm
      have he := Finset.mem_singleton.mp hm
      subst m
      apply explicitFilterMember
      refine ⟨by norm_num, ?_⟩
      exact Or.inr ⟨2, by norm_num, 61, by norm_num, by norm_num, by norm_num, by norm_num⟩
    have h := Finset.card_le_card hsub
    have hc : F.card = 1 := by decide
    rw [hc] at h
    exact (Nat.cast_le (α := ℝ)).2 h
  · let F : Finset ℕ := {145}
    have hsub : F ⊆ (Finset.Icc 145 155).filter (fun m => Nat.Prime m ∨ ∃ p ∈ Finset.Icc 2 m, ∃ q ∈ Finset.Icc p m, Nat.Prime p ∧ Nat.Prime q ∧ p*q=m) := by
      intro m hm
      have he := Finset.mem_singleton.mp hm
      subst m
      apply explicitFilterMember
      refine ⟨by norm_num, ?_⟩
      exact Or.inr ⟨5, by norm_num, 29, by norm_num, by norm_num, by norm_num, by norm_num⟩
    have h := Finset.card_le_card hsub
    have hc : F.card = 1 := by decide
    rw [hc] at h
    exact (Nat.cast_le (α := ℝ)).2 h
  · let F : Finset ℕ := {173}
    have hsub : F ⊆ (Finset.Icc 170 181).filter (fun m => Nat.Prime m ∨ ∃ p ∈ Finset.Icc 2 m, ∃ q ∈ Finset.Icc p m, Nat.Prime p ∧ Nat.Prime q ∧ p*q=m) := by
      intro m hm
      have he := Finset.mem_singleton.mp hm
      subst m
      apply explicitFilterMember
      refine ⟨by norm_num, ?_⟩
      exact Or.inl (by norm_num)
    have h := Finset.card_le_card hsub
    have hc : F.card = 1 := by decide
    rw [hc] at h
    exact (Nat.cast_le (α := ℝ)).2 h
  · let F : Finset ℕ := {197}
    have hsub : F ⊆ (Finset.Icc 197 209).filter (fun m => Nat.Prime m ∨ ∃ p ∈ Finset.Icc 2 m, ∃ q ∈ Finset.Icc p m, Nat.Prime p ∧ Nat.Prime q ∧ p*q=m) := by
      intro m hm
      have he := Finset.mem_singleton.mp hm
      subst m
      apply explicitFilterMember
      refine ⟨by norm_num, ?_⟩
      exact Or.inl (by norm_num)
    have h := Finset.card_le_card hsub
    have hc : F.card = 1 := by decide
    rw [hc] at h
    exact (Nat.cast_le (α := ℝ)).2 h
  · let F : Finset ℕ := {226}
    have hsub : F ⊆ (Finset.Icc 226 239).filter (fun m => Nat.Prime m ∨ ∃ p ∈ Finset.Icc 2 m, ∃ q ∈ Finset.Icc p m, Nat.Prime p ∧ Nat.Prime q ∧ p*q=m) := by
      intro m hm
      have he := Finset.mem_singleton.mp hm
      subst m
      apply explicitFilterMember
      refine ⟨by norm_num, ?_⟩
      exact Or.inr ⟨2, by norm_num, 113, by norm_num, by norm_num, by norm_num, by norm_num⟩
    have h := Finset.card_le_card hsub
    have hc : F.card = 1 := by decide
    rw [hc] at h
    exact (Nat.cast_le (α := ℝ)).2 h
  · let F : Finset ℕ := {257}
    have hsub : F ⊆ (Finset.Icc 257 271).filter (fun m => Nat.Prime m ∨ ∃ p ∈ Finset.Icc 2 m, ∃ q ∈ Finset.Icc p m, Nat.Prime p ∧ Nat.Prime q ∧ p*q=m) := by
      intro m hm
      have he := Finset.mem_singleton.mp hm
      subst m
      apply explicitFilterMember
      refine ⟨by norm_num, ?_⟩
      exact Or.inl (by norm_num)
    have h := Finset.card_le_card hsub
    have hc : F.card = 1 := by decide
    rw [hc] at h
    exact (Nat.cast_le (α := ℝ)).2 h
  · let F : Finset ℕ := {291}
    have hsub : F ⊆ (Finset.Icc 290 305).filter (fun m => Nat.Prime m ∨ ∃ p ∈ Finset.Icc 2 m, ∃ q ∈ Finset.Icc p m, Nat.Prime p ∧ Nat.Prime q ∧ p*q=m) := by
      intro m hm
      have he := Finset.mem_singleton.mp hm
      subst m
      apply explicitFilterMember
      refine ⟨by norm_num, ?_⟩
      exact Or.inr ⟨3, by norm_num, 97, by norm_num, by norm_num, by norm_num, by norm_num⟩
    have h := Finset.card_le_card hsub
    have hc : F.card = 1 := by decide
    rw [hc] at h
    exact (Nat.cast_le (α := ℝ)).2 h
  · let F : Finset ℕ := {326}
    have hsub : F ⊆ (Finset.Icc 325 341).filter (fun m => Nat.Prime m ∨ ∃ p ∈ Finset.Icc 2 m, ∃ q ∈ Finset.Icc p m, Nat.Prime p ∧ Nat.Prime q ∧ p*q=m) := by
      intro m hm
      have he := Finset.mem_singleton.mp hm
      subst m
      apply explicitFilterMember
      refine ⟨by norm_num, ?_⟩
      exact Or.inr ⟨2, by norm_num, 163, by norm_num, by norm_num, by norm_num, by norm_num⟩
    have h := Finset.card_le_card hsub
    have hc : F.card = 1 := by decide
    rw [hc] at h
    exact (Nat.cast_le (α := ℝ)).2 h
  · let F : Finset ℕ := {362}
    have hsub : F ⊆ (Finset.Icc 362 379).filter (fun m => Nat.Prime m ∨ ∃ p ∈ Finset.Icc 2 m, ∃ q ∈ Finset.Icc p m, Nat.Prime p ∧ Nat.Prime q ∧ p*q=m) := by
      intro m hm
      have he := Finset.mem_singleton.mp hm
      subst m
      apply explicitFilterMember
      refine ⟨by norm_num, ?_⟩
      exact Or.inr ⟨2, by norm_num, 181, by norm_num, by norm_num, by norm_num, by norm_num⟩
    have h := Finset.card_le_card hsub
    have hc : F.card = 1 := by decide
    rw [hc] at h
    exact (Nat.cast_le (α := ℝ)).2 h
  · let F : Finset ℕ := {401}
    have hsub : F ⊆ (Finset.Icc 401 419).filter (fun m => Nat.Prime m ∨ ∃ p ∈ Finset.Icc 2 m, ∃ q ∈ Finset.Icc p m, Nat.Prime p ∧ Nat.Prime q ∧ p*q=m) := by
      intro m hm
      have he := Finset.mem_singleton.mp hm
      subst m
      apply explicitFilterMember
      refine ⟨by norm_num, ?_⟩
      exact Or.inl (by norm_num)
    have h := Finset.card_le_card hsub
    have hc : F.card = 1 := by decide
    rw [hc] at h
    exact (Nat.cast_le (α := ℝ)).2 h
  · let F : Finset ℕ := {443}
    have hsub : F ⊆ (Finset.Icc 442 461).filter (fun m => Nat.Prime m ∨ ∃ p ∈ Finset.Icc 2 m, ∃ q ∈ Finset.Icc p m, Nat.Prime p ∧ Nat.Prime q ∧ p*q=m) := by
      intro m hm
      have he := Finset.mem_singleton.mp hm
      subst m
      apply explicitFilterMember
      refine ⟨by norm_num, ?_⟩
      exact Or.inl (by norm_num)
    have h := Finset.card_le_card hsub
    have hc : F.card = 1 := by decide
    rw [hc] at h
    exact (Nat.cast_le (α := ℝ)).2 h
  · let F : Finset ℕ := {485}
    have hsub : F ⊆ (Finset.Icc 485 505).filter (fun m => Nat.Prime m ∨ ∃ p ∈ Finset.Icc 2 m, ∃ q ∈ Finset.Icc p m, Nat.Prime p ∧ Nat.Prime q ∧ p*q=m) := by
      intro m hm
      have he := Finset.mem_singleton.mp hm
      subst m
      apply explicitFilterMember
      refine ⟨by norm_num, ?_⟩
      exact Or.inr ⟨5, by norm_num, 97, by norm_num, by norm_num, by norm_num, by norm_num⟩
    have h := Finset.card_le_card hsub
    have hc : F.card = 1 := by decide
    rw [hc] at h
    exact (Nat.cast_le (α := ℝ)).2 h
  · let F : Finset ℕ := {533}
    have hsub : F ⊆ (Finset.Icc 530 551).filter (fun m => Nat.Prime m ∨ ∃ p ∈ Finset.Icc 2 m, ∃ q ∈ Finset.Icc p m, Nat.Prime p ∧ Nat.Prime q ∧ p*q=m) := by
      intro m hm
      have he := Finset.mem_singleton.mp hm
      subst m
      apply explicitFilterMember
      refine ⟨by norm_num, ?_⟩
      exact Or.inr ⟨13, by norm_num, 41, by norm_num, by norm_num, by norm_num, by norm_num⟩
    have h := Finset.card_le_card hsub
    have hc : F.card = 1 := by decide
    rw [hc] at h
    exact (Nat.cast_le (α := ℝ)).2 h
  · let F : Finset ℕ := {577}
    have hsub : F ⊆ (Finset.Icc 577 599).filter (fun m => Nat.Prime m ∨ ∃ p ∈ Finset.Icc 2 m, ∃ q ∈ Finset.Icc p m, Nat.Prime p ∧ Nat.Prime q ∧ p*q=m) := by
      intro m hm
      have he := Finset.mem_singleton.mp hm
      subst m
      apply explicitFilterMember
      refine ⟨by norm_num, ?_⟩
      exact Or.inl (by norm_num)
    have h := Finset.card_le_card hsub
    have hc : F.card = 1 := by decide
    rw [hc] at h
    exact (Nat.cast_le (α := ℝ)).2 h
  · let F : Finset ℕ := {626}
    have hsub : F ⊆ (Finset.Icc 626 649).filter (fun m => Nat.Prime m ∨ ∃ p ∈ Finset.Icc 2 m, ∃ q ∈ Finset.Icc p m, Nat.Prime p ∧ Nat.Prime q ∧ p*q=m) := by
      intro m hm
      have he := Finset.mem_singleton.mp hm
      subst m
      apply explicitFilterMember
      refine ⟨by norm_num, ?_⟩
      exact Or.inr ⟨2, by norm_num, 313, by norm_num, by norm_num, by norm_num, by norm_num⟩
    have h := Finset.card_le_card hsub
    have hc : F.card = 1 := by decide
    rw [hc] at h
    exact (Nat.cast_le (α := ℝ)).2 h
  · let F : Finset ℕ := {677}
    have hsub : F ⊆ (Finset.Icc 677 701).filter (fun m => Nat.Prime m ∨ ∃ p ∈ Finset.Icc 2 m, ∃ q ∈ Finset.Icc p m, Nat.Prime p ∧ Nat.Prime q ∧ p*q=m) := by
      intro m hm
      have he := Finset.mem_singleton.mp hm
      subst m
      apply explicitFilterMember
      refine ⟨by norm_num, ?_⟩
      exact Or.inl (by norm_num)
    have h := Finset.card_le_card hsub
    have hc : F.card = 1 := by decide
    rw [hc] at h
    exact (Nat.cast_le (α := ℝ)).2 h
  · let F : Finset ℕ := {731}
    have hsub : F ⊆ (Finset.Icc 730 755).filter (fun m => Nat.Prime m ∨ ∃ p ∈ Finset.Icc 2 m, ∃ q ∈ Finset.Icc p m, Nat.Prime p ∧ Nat.Prime q ∧ p*q=m) := by
      intro m hm
      have he := Finset.mem_singleton.mp hm
      subst m
      apply explicitFilterMember
      refine ⟨by norm_num, ?_⟩
      exact Or.inr ⟨17, by norm_num, 43, by norm_num, by norm_num, by norm_num, by norm_num⟩
    have h := Finset.card_le_card hsub
    have hc : F.card = 1 := by decide
    rw [hc] at h
    exact (Nat.cast_le (α := ℝ)).2 h
  · let F : Finset ℕ := {785}
    have hsub : F ⊆ (Finset.Icc 785 811).filter (fun m => Nat.Prime m ∨ ∃ p ∈ Finset.Icc 2 m, ∃ q ∈ Finset.Icc p m, Nat.Prime p ∧ Nat.Prime q ∧ p*q=m) := by
      intro m hm
      have he := Finset.mem_singleton.mp hm
      subst m
      apply explicitFilterMember
      refine ⟨by norm_num, ?_⟩
      exact Or.inr ⟨5, by norm_num, 157, by norm_num, by norm_num, by norm_num, by norm_num⟩
    have h := Finset.card_le_card hsub
    have hc : F.card = 1 := by decide
    rw [hc] at h
    exact (Nat.cast_le (α := ℝ)).2 h
  · let F : Finset ℕ := {842}
    have hsub : F ⊆ (Finset.Icc 842 869).filter (fun m => Nat.Prime m ∨ ∃ p ∈ Finset.Icc 2 m, ∃ q ∈ Finset.Icc p m, Nat.Prime p ∧ Nat.Prime q ∧ p*q=m) := by
      intro m hm
      have he := Finset.mem_singleton.mp hm
      subst m
      apply explicitFilterMember
      refine ⟨by norm_num, ?_⟩
      exact Or.inr ⟨2, by norm_num, 421, by norm_num, by norm_num, by norm_num, by norm_num⟩
    have h := Finset.card_le_card hsub
    have hc : F.card = 1 := by decide
    rw [hc] at h
    exact (Nat.cast_le (α := ℝ)).2 h
  · let F : Finset ℕ := {901}
    have hsub : F ⊆ (Finset.Icc 901 929).filter (fun m => Nat.Prime m ∨ ∃ p ∈ Finset.Icc 2 m, ∃ q ∈ Finset.Icc p m, Nat.Prime p ∧ Nat.Prime q ∧ p*q=m) := by
      intro m hm
      have he := Finset.mem_singleton.mp hm
      subst m
      apply explicitFilterMember
      refine ⟨by norm_num, ?_⟩
      exact Or.inr ⟨17, by norm_num, 53, by norm_num, by norm_num, by norm_num, by norm_num⟩
    have h := Finset.card_le_card hsub
    have hc : F.card = 1 := by decide
    rw [hc] at h
    exact (Nat.cast_le (α := ℝ)).2 h
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
