module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace SharpBounds

/-- Zaslavsky Hyperplane Regions in ℝ^{5} for 12 Hyperplanes ≥ C (Exact 1586) (Maximum regions cut by 12 general-position hyperplanes in ℝ^5). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((∑ i ∈ Finset.range 6, Nat.choose 12 i : ℕ) : ℝ)

theorem target_bound : target_pred (1586) := by
  norm_num [target_pred, Finset.sum_range_succ, Finset.sum_range_zero,
    Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial_succ, Nat.descFactorial_zero,
    Nat.factorial_succ, Nat.factorial_zero]

end SharpBounds

#print axioms SharpBounds.target_bound
