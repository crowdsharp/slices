module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/no/b56-norm-condition-det-2x2/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for 2×2 Frobenius–Determinant AM-GM:
    `C · |det A| ≤ ‖A‖_F²` (exact `C = 2`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ A : Matrix (Fin 2) (Fin 2) ℝ,
    C * |A.det| ≤ ∑ i : Fin 2, ∑ j : Fin 2, (A i j) ^ 2

theorem target_bound : target_pred (2) := by
  unfold target_pred
  intro A
  simp only [Matrix.det_fin_two, Fin.sum_univ_two]
  rcases le_total 0 (A 0 0 * A 1 1 - A 0 1 * A 1 0) with h | h
  · rw [abs_of_nonneg h]
    nlinarith only [sq_nonneg (A 0 0 - A 1 1), sq_nonneg (A 0 1 + A 1 0)]
  · rw [abs_of_nonpos h]
    nlinarith only [sq_nonneg (A 0 0 + A 1 1), sq_nonneg (A 0 1 - A 1 0)]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
