module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.NormNum

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ha/b133-half-pell-lucas-h8/ (exclude .lake/) -/


namespace SharpBounds

/-- Half Pell–Lucas Number H_{8} (√2 Convergent Numerator) ≥ C (Exact 577) (Exact 8-th √2 convergent numerator H_8 (satisfies H_8² - 2 P_8² = (-1)^8)). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((∑ k ∈ Finset.range (8 / 2 + 1), Nat.choose 8 (2 * k) * 2 ^ k : ℕ) : ℝ)

theorem target_bound : target_pred (577) := by
  norm_num [target_pred, Finset.sum_range_succ, Finset.sum_range_zero,
    Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial_succ, Nat.descFactorial_zero,
    Nat.factorial_succ, Nat.factorial_zero]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
