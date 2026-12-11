/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_2x2_trace_det_zero_implies_square_zero_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_2x2_trace_det_zero_implies_square_zero_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-2x2-trace-det-zero-implies-square-zero`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-2x2-trace-det-zero-implies-square-zero/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- 2×2 Trace-Zero Determinant-Zero Nilpotency Lemma (tr(A) = 0 ∧ det(A) = 0 ⟹ A² = 0) (`lemma-2x2-trace-det-zero-implies-square-zero`): Proves over any commutative ring R that vanishing trace and determinant immediately force A² = 0 for 2×2 matrices. -/
def lemma_2x2_trace_det_zero_implies_square_zero_spec : Prop :=
  ∀ {R : Type} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R),
    A 0 0 + A 1 1 = 0 → A 0 0 * A 1 1 - A 0 1 * A 1 0 = 0 → A * A = 0

private theorem matrix_two_char {R : Type} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) :
    A*A - (A 0 0+A 1 1) • A +
      (A 0 0*A 1 1-A 0 1*A 1 0) • (1 : Matrix (Fin 2) (Fin 2) R) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
    <;> ring

theorem target_lemma : lemma_2x2_trace_det_zero_implies_square_zero_spec := by
  intro R _ A ht hd
  have h := matrix_two_char A
  rw [ht,hd] at h
  simpa using h

end CrowdSharp.Lemmas



#print axioms CrowdSharp.Lemmas.target_lemma
