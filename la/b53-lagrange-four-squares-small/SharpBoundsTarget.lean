module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.NumberTheory.SumFourSquares
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/la/b53-lagrange-four-squares-small/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Lagrange's Four-Square Theorem:
    there exists `k ≤ C` (exact `4`) such that every `n : ℕ` is a sum of `k` squares of natural numbers. -/
def target_pred (C : ℝ) : Prop :=
  ∃ k : ℕ, (k : ℝ) ≤ C ∧ ∀ n : ℕ, ∃ f : Fin k → ℕ, (∑ i : Fin k, (f i) ^ 2) = n

theorem target_bound : target_pred (4) := by
  unfold target_pred
  refine ⟨4, by norm_num, ?_⟩
  intro n
  obtain ⟨a, b, c, d, h⟩ := Nat.sum_four_squares n
  refine ⟨![a, b, c, d], ?_⟩
  simpa only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Matrix.vecHead, Matrix.vecTail, add_zero, add_assoc] using h

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
