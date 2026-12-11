import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

namespace SharpBounds

/-- Certified multiplicity `N(1540) ≥ C` of `1540` as an interior binomial coefficient `Nat.choose n k` (`C = 6` exact). -/
def target_pred (C : ℝ) : Prop :=
  ∃ S : Finset (ℕ × ℕ), C ≤ (S.card : ℝ) ∧
    ∀ u ∈ S, 1 ≤ u.2 ∧ u.2 < u.1 ∧ Nat.choose u.1 u.2 = 1540

end SharpBounds

namespace SharpBounds

private def sample : Finset (ℕ × ℕ) := {(22, 3), (22, 19), (56, 2), (56, 54), (1540, 1), (1540, 1539)}

private theorem sample_card : sample.card = 6 := by decide

private theorem sample_property (p : ℕ × ℕ) (hp : p ∈ sample) :
    2 ≤ p.1 ∧ p.1 ≤ 1540 ∧ 1 ≤ p.2 ∧ p.2 < p.1 ∧ Nat.choose p.1 p.2 = 1540 := by
  simp only [sample, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    change Nat.choose 22 3 = 1540
    rw [Nat.choose_eq_fast_choose]
    decide
  · refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    change Nat.choose 22 19 = 1540
    rw [show (19:ℕ)=22-3 by decide, Nat.choose_symm (by decide : 3≤22)]
    rw [Nat.choose_eq_fast_choose]
    decide
  · refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    change Nat.choose 56 2 = 1540
    rw [Nat.choose_eq_fast_choose]
    decide
  · refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    change Nat.choose 56 54 = 1540
    rw [show (54:ℕ)=56-2 by decide, Nat.choose_symm (by decide : 2≤56)]
    rw [Nat.choose_eq_fast_choose]
    decide
  · refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    change Nat.choose 1540 1 = 1540
    rw [Nat.choose_eq_fast_choose]
    decide
  · refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    change Nat.choose 1540 1539 = 1540
    rw [show (1539:ℕ)=1540-1 by decide, Nat.choose_symm (by decide : 1≤1540)]
    rw [Nat.choose_eq_fast_choose]
    decide

theorem target_bound : target_pred (6 : ℝ) := by
  refine ⟨sample, by rw [sample_card]; norm_num, ?_⟩
  intro p hp
  exact (sample_property p hp).2.2

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
