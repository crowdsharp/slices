module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace SharpBounds

/-- Exact Pell Number P_{11} ≥ C (Exact 5741) (Exact 11-th Pell number (denominators of √2 convergents)). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((∑ k ∈ Finset.range ((11 + 1) / 2), Nat.choose 11 (2 * k + 1) * 2 ^ k : ℕ) : ℝ)

theorem target_bound : target_pred (5741) := by
  norm_num [target_pred, Finset.sum_range_succ, Finset.sum_range_zero,
    Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial_succ, Nat.descFactorial_zero,
    Nat.factorial_succ, Nat.factorial_zero]

end SharpBounds

#print axioms SharpBounds.target_bound
