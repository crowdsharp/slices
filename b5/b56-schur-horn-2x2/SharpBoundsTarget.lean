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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/sc/b56-schur-horn-2x2/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for 2×2 Schur–Horn Diagonal Majorization:
    if `λ_min · ‖x‖² ≤ x^T A x ≤ λ_max · ‖x‖²` for all `x`, then `A 0 0 ≤ C · λ_max` (exact `C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (A : Matrix (Fin 2) (Fin 2) ℝ) (lmax : ℝ),
    0 ≤ lmax →
    (∀ x : Fin 2 → ℝ, (∑ i, ∑ j, x i * A i j * x j) ≤ lmax * ∑ i, (x i) ^ 2) →
    A 0 0 ≤ C * lmax ∧ A 1 1 ≤ C * lmax

theorem target_bound : target_pred (1) := by
  unfold target_pred
  intro A l hl H
  constructor
  · have h := H (fun i => if i = 0 then 1 else 0)
    norm_num [Fin.sum_univ_two] at h ⊢
    exact h
  · have h := H (fun i => if i = 1 then 1 else 0)
    norm_num [Fin.sum_univ_two] at h ⊢
    exact h

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
