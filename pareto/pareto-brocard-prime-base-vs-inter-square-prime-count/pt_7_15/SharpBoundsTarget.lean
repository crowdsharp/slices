import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases

open scoped Classical

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification — Odd Prime p_n vs. Exact Brocard Prime Count π(p_{n+1}²) − π(p_n²) (`pareto-brocard-prime-base-vs-inter-square-prime-count`):
    2D consecutive odd prime base p_n ∈ {3, 5, 7} vs. exact prime count inside (p_n², p_{n+1}²). -/
def primesBetweenSq (a b : ℕ) : ℕ :=
  ((Finset.Ioo (a * a) (b * b)).filter Nat.Prime).card

noncomputable def pareto_pred (x y : ℝ) : Prop :=
  3 ≤ x ∧ 5 ≤ y ∧
  ((3 ≤ x ∧ y ≤ (primesBetweenSq 3 5 : ℝ)) ∨
   (5 ≤ x ∧ y ≤ (primesBetweenSq 5 7 : ℝ)) ∨
   (7 ≤ x ∧ y ≤ (primesBetweenSq 7 11 : ℝ)))

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
private theorem brocard_7_11 : 15 ≤ ((Finset.Ioo (7 ^ 2) (11 ^ 2)).filter Nat.Prime).card := by
  let S : Finset ℕ := {53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113}
  have count : S.card = 15 := by decide
  refine count.ge.trans (Finset.card_le_card ?_)
  intro n hn
  simp [S] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

theorem target_point : pareto_pred (7) (15) := by
  refine ⟨by norm_num,by norm_num,Or.inr (Or.inr ⟨le_rfl,?_⟩)⟩
  have h : 15 ≤ primesBetweenSq 7 11 := brocard_7_11
  exact_mod_cast h
end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
