import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

namespace SharpBounds

/-- Certified multiplicity `N(120) ≥ C` of `120` as an interior binomial coefficient `C(n, k)` (`1 ≤ k < n`)
    in Pascal's triangle (`C = 6` via `k ∈ {1, 2, 3, 7, 14, 119}`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ S : Finset (ℕ × ℕ), C ≤ (S.card : ℝ) ∧
    ∀ u ∈ S, 1 ≤ u.2 ∧ u.2 < u.1 ∧ Nat.choose u.1 u.2 = 120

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

theorem target_bound : target_pred (6 : ℝ) := by
  refine ⟨sample, by rw [sample_card]; norm_num, ?_⟩
  intro p hp
  exact (sample_property p hp).2.2

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
