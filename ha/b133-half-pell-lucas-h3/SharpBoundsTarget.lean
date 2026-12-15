module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace SharpBounds

/-- Half Pell–Lucas Number H_{3} (√2 Convergent Numerator) ≥ C (Exact 7) (Exact 3-th √2 convergent numerator H_3 (satisfies H_3² - 2 P_3² = (-1)^3)). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((∑ k ∈ Finset.range (3 / 2 + 1), Nat.choose 3 (2 * k) * 2 ^ k : ℕ) : ℝ)

theorem target_bound : target_pred (7) := by
  norm_num [target_pred, Finset.sum_range_succ, Finset.sum_range_zero,
    Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial_succ, Nat.descFactorial_zero,
    Nat.factorial_succ, Nat.factorial_zero]

end SharpBounds

#print axioms SharpBounds.target_bound
