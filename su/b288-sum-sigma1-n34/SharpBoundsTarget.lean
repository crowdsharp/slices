import Mathlib.Basic.Real.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Summatory Divisor Power Σ σ_1(k) through n = 34 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (∑ k ∈ Finset.Icc 1 34, ∑ d ∈ Nat.divisors k, ((d : ℝ) ^ 1))

end SharpBounds

namespace SharpBounds
private theorem exact_value :
    (∑ k ∈ Finset.Icc 1 34, ∑ d ∈ Nat.divisors k, ((d : ℝ)^1)) = (959 : ℝ) := by
  have h1 : Nat.divisors 1 = {1} := by decide
  have h2 : Nat.divisors 2 = {1, 2} := by decide
  have h3 : Nat.divisors 3 = {1, 3} := by decide
  have h4 : Nat.divisors 4 = {1, 2, 4} := by decide
  have h5 : Nat.divisors 5 = {1, 5} := by decide
  have h6 : Nat.divisors 6 = {1, 2, 3, 6} := by decide
  have h7 : Nat.divisors 7 = {1, 7} := by decide
  have h8 : Nat.divisors 8 = {1, 2, 4, 8} := by decide
  have h9 : Nat.divisors 9 = {1, 3, 9} := by decide
  have h10 : Nat.divisors 10 = {1, 2, 5, 10} := by decide
  have h11 : Nat.divisors 11 = {1, 11} := by decide
  have h12 : Nat.divisors 12 = {1, 2, 3, 4, 6, 12} := by decide
  have h13 : Nat.divisors 13 = {1, 13} := by decide
  have h14 : Nat.divisors 14 = {1, 2, 7, 14} := by decide
  have h15 : Nat.divisors 15 = {1, 3, 5, 15} := by decide
  have h16 : Nat.divisors 16 = {1, 2, 4, 8, 16} := by decide
  have h17 : Nat.divisors 17 = {1, 17} := by decide
  have h18 : Nat.divisors 18 = {1, 2, 3, 6, 9, 18} := by decide
  have h19 : Nat.divisors 19 = {1, 19} := by decide
  have h20 : Nat.divisors 20 = {1, 2, 4, 5, 10, 20} := by decide
  have h21 : Nat.divisors 21 = {1, 3, 7, 21} := by decide
  have h22 : Nat.divisors 22 = {1, 2, 11, 22} := by decide
  have h23 : Nat.divisors 23 = {1, 23} := by decide
  have h24 : Nat.divisors 24 = {1, 2, 3, 4, 6, 8, 12, 24} := by decide
  have h25 : Nat.divisors 25 = {1, 5, 25} := by decide
  have h26 : Nat.divisors 26 = {1, 2, 13, 26} := by decide
  have h27 : Nat.divisors 27 = {1, 3, 9, 27} := by decide
  have h28 : Nat.divisors 28 = {1, 2, 4, 7, 14, 28} := by decide
  have h29 : Nat.divisors 29 = {1, 29} := by decide
  have h30 : Nat.divisors 30 = {1, 2, 3, 5, 6, 10, 15, 30} := by decide
  have h31 : Nat.divisors 31 = {1, 31} := by decide
  have h32 : Nat.divisors 32 = {1, 2, 4, 8, 16, 32} := by decide
  have h33 : Nat.divisors 33 = {1, 3, 11, 33} := by decide
  have h34 : Nat.divisors 34 = {1, 2, 17, 34} := by decide
  have hRange : Finset.Icc (1 : ℕ) 34 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34} := by decide
  rw [hRange]
  norm_num [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34]

theorem target_bound : target_pred (959 : ℝ) := by
  unfold target_pred
  rw [exact_value]

theorem upper_bound_for_any_valid_constant (C : ℝ) (h : target_pred C) : C ≤ (959 : ℝ) := by
  simpa only [target_pred, exact_value] using h

end SharpBounds

#print axioms SharpBounds.target_bound
#print axioms SharpBounds.upper_bound_for_any_valid_constant
