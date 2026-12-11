module

public import Mathlib.Algebra.BigOperators.Fin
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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/sc/b56-schur-product-psd-2x2/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for 2×2 Schur Hadamard-Product Inequality:
    for 2×2 PSD `A, B`, `C · det A · det B ≤ det(A ∘ B)` (exact `C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ A B : Matrix (Fin 2) (Fin 2) ℝ,
    A 0 1 = A 1 0 → B 0 1 = B 1 0 →
    0 ≤ A 0 0 → 0 ≤ A 1 1 → 0 ≤ A.det →
    0 ≤ B 0 0 → 0 ≤ B 1 1 → 0 ≤ B.det →
    C * A.det * B.det ≤ (A 0 0 * B 0 0) * (A 1 1 * B 1 1) - (A 0 1 * B 0 1) ^ 2

theorem target_bound : target_pred (1) := by
  unfold target_pred
  intro A B ha hb _ _ hA _ _ hB
  simp only [Matrix.det_fin_two, ← ha] at hA
  simp only [Matrix.det_fin_two, ← hb] at hB
  simp only [one_mul, Matrix.det_fin_two, ← ha, ← hb]
  nlinarith only [mul_nonneg hA (sq_nonneg (B 0 1)), mul_nonneg (sq_nonneg (A 0 1)) hB]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
