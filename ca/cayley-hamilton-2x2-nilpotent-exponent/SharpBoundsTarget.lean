/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_prop (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_prop (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ca/cayley-hamilton-2x2-nilpotent-exponent/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Basic.Real.Basic

open scoped Classical

namespace SharpBounds

/-- Classical ∀n Capstone Constant — Sharp Nilpotency Exponent Cap for All 2×2 Nilpotent Matrices Over Fields (A^C = 0 at C = 2) (`cayley-hamilton-2x2-nilpotent-exponent`):
    Sharp upper bound 2 on the nilpotency index of any 2×2 real matrix. -/
def target_prop (C : ℝ) : Prop :=
  (2 : ℝ) ≤ C ∧
  ∀ A : Matrix (Fin 2) (Fin 2) ℝ,
    A 0 0 + A 1 1 = 0 → A 0 0 * A 1 1 - A 0 1 * A 1 0 = 0 → A * A = 0

private theorem matrix_two_char {R : Type} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) :
    A*A - (A 0 0+A 1 1) • A +
      (A 0 0*A 1 1-A 0 1*A 1 0) • (1 : Matrix (Fin 2) (Fin 2) R) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
    <;> ring

theorem target_bound : target_prop 2 := by
  refine ⟨le_rfl, ?_⟩
  intro A ht hd
  have h := matrix_two_char A
  rw [ht,hd] at h
  simpa using h

end SharpBounds



#print axioms SharpBounds.target_bound
