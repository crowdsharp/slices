import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

open Classical

namespace SharpBounds

/-- Smallest Integer t ≥ 2 Appearing at Least 6 Times in Pascal's Triangle (t ≤ C) (`min{t >= 2 : |{(n, k) : 1 <= k < n, C(n, k) = t}| >= 6} <= C  (210 -> sharp 120)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ t : ℕ, 2 ≤ t ∧ 6 ≤ (((Finset.Icc 2 120 ×ˢ Finset.Icc 1 119).filter (fun nk => nk.2 < nk.1 ∧ Nat.choose nk.1 nk.2 = t)).card) ∧ (t : ℝ) ≤ C

end SharpBounds

namespace SharpBounds

private def sample : Finset (ℕ × ℕ) := {(10, 3), (10, 7), (16, 2), (16, 14), (120, 1), (120, 119)}

private theorem sample_card : sample.card = 6 := by decide

private theorem sample_property (p : ℕ × ℕ) (hp : p ∈ sample) :
    2 ≤ p.1 ∧ p.1 ≤ 120 ∧ 1 ≤ p.2 ∧ p.2 < p.1 ∧ Nat.choose p.1 p.2 = 120 := by
  simp only [sample, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    change Nat.choose 10 3 = 120
    rw [Nat.choose_eq_fast_choose]
    decide
  · refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    change Nat.choose 10 7 = 120
    rw [show (7:ℕ)=10-3 by decide, Nat.choose_symm (by decide : 3≤10)]
    rw [Nat.choose_eq_fast_choose]
    decide
  · refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    change Nat.choose 16 2 = 120
    rw [Nat.choose_eq_fast_choose]
    decide
  · refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    change Nat.choose 16 14 = 120
    rw [show (14:ℕ)=16-2 by decide, Nat.choose_symm (by decide : 2≤16)]
    rw [Nat.choose_eq_fast_choose]
    decide
  · refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    change Nat.choose 120 1 = 120
    rw [Nat.choose_eq_fast_choose]
    decide
  · refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    change Nat.choose 120 119 = 120
    rw [show (119:ℕ)=120-1 by decide, Nat.choose_symm (by decide : 1≤120)]
    rw [Nat.choose_eq_fast_choose]
    decide

set_option maxRecDepth 10000 in
private theorem sample_subset :
    sample ⊆ ((Finset.Icc 2 120 ×ˢ Finset.Icc 1 119).filter
      (fun nk => nk.2 < nk.1 ∧ Nat.choose nk.1 nk.2 = 120)) := by
  intro p hp
  rcases sample_property p hp with ⟨hn₁, hn₂, hk₁, hk₂, he⟩
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hn₁,hn₂⟩,
      Finset.mem_Icc.mpr ⟨hk₁, by omega⟩⟩, hk₂, he⟩

theorem target_bound : target_pred (120 : ℝ) := by
  have h := Finset.card_le_card sample_subset
  rw [sample_card] at h
  exact ⟨120, by decide, h, by norm_num⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
