import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Hardy–Littlewood twin-prime constant partial product to `97`: `2 * ∏_{3 ≤ p ≤ 97} p(p-2)/(p-1)^2 ≤ C` (`C = 1.34`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let N : ℕ := 97
  2 * (∏ p ∈ (Finset.Icc 3 N).filter Nat.Prime, ((p : ℝ) * ((p : ℝ) - 2)) / (((p : ℝ) - 1) ^ 2)) ≤ C

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (35581668485730147314063883241836825223/26899683491522321347525241437421568000) := by
  have hp : (Finset.Icc 3 97).filter Nat.Prime = {3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97} := by decide
  change 2 * (∏ p ∈ (Finset.Icc 3 97).filter Nat.Prime,
    ((p:ℝ) * ((p:ℝ)-2))/(((p:ℝ)-1)^2)) ≤ _
  rw [hp]
  norm_num [Finset.prod_insert]

end SharpBounds

#print axioms SharpBounds.target_bound
