import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

namespace SharpBounds

/-- Certified multiplicity `N(3003) ≥ C` of `3003` as an interior binomial coefficient `C(n, k)` (`1 ≤ k < n`)
    in Pascal's triangle (`C = 8` current world record). -/
def target_pred (C : ℝ) : Prop :=
  ∃ S : Finset (ℕ × ℕ), C ≤ (S.card : ℝ) ∧
    ∀ u ∈ S, 1 ≤ u.2 ∧ u.2 < u.1 ∧ Nat.choose u.1 u.2 = 3003

end SharpBounds

namespace SharpBounds

private def sample : Finset (ℕ × ℕ) := {(14, 6), (14, 8), (15, 5), (15, 10), (78, 2), (78, 76), (3003, 1), (3003, 3002)}

private theorem sample_card : sample.card = 8 := by decide

private theorem sample_property (p : ℕ × ℕ) (hp : p ∈ sample) :
    2 ≤ p.1 ∧ p.1 ≤ 3003 ∧ 1 ≤ p.2 ∧ p.2 < p.1 ∧ Nat.choose p.1 p.2 = 3003 := by
  simp only [sample, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    change Nat.choose 14 6 = 3003
    rw [Nat.choose_eq_fast_choose]
    decide
  · refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    change Nat.choose 14 8 = 3003
    rw [show (8:ℕ)=14-6 by decide, Nat.choose_symm (by decide : 6≤14)]
    rw [Nat.choose_eq_fast_choose]
    decide
  · refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    change Nat.choose 15 5 = 3003
    rw [Nat.choose_eq_fast_choose]
    decide
  · refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    change Nat.choose 15 10 = 3003
    rw [show (10:ℕ)=15-5 by decide, Nat.choose_symm (by decide : 5≤15)]
    rw [Nat.choose_eq_fast_choose]
    decide
  · refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    change Nat.choose 78 2 = 3003
    rw [Nat.choose_eq_fast_choose]
    decide
  · refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    change Nat.choose 78 76 = 3003
    rw [show (76:ℕ)=78-2 by decide, Nat.choose_symm (by decide : 2≤78)]
    rw [Nat.choose_eq_fast_choose]
    decide
  · refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    change Nat.choose 3003 1 = 3003
    rw [Nat.choose_eq_fast_choose]
    decide
  · refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    change Nat.choose 3003 3002 = 3003
    rw [show (3002:ℕ)=3003-1 by decide, Nat.choose_symm (by decide : 1≤3003)]
    rw [Nat.choose_eq_fast_choose]
    decide

theorem target_bound : target_pred (8 : ℝ) := by
  refine ⟨sample, by rw [sample_card]; norm_num, ?_⟩
  intro p hp
  exact (sample_property p hp).2.2

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
