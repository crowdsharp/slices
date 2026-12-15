/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_bendixson_skew_zero_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_bendixson_skew_zero_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-bendixson-skew-zero`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-bendixson-skew-zero/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

namespace CrowdSharp.Lemmas

/-- Skew-Symmetric Quadratic Form Vanishes: x^T ((A - Aᵀ)/2) x = 0 -/
noncomputable def lemma_bendixson_skew_zero_spec : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ),
    (∑ i : Fin n, ∑ j : Fin n, x i * A i j * x j) =
      ∑ i : Fin n, ∑ j : Fin n, x i * ((A i j + A j i) / 2) * x j

theorem target_lemma : lemma_bendixson_skew_zero_spec := by
  intro n A x
  have hr : (∑ i : Fin n, ∑ j : Fin n, x i * A j i * x j) =
      ∑ i : Fin n, ∑ j : Fin n, x i * A i j * x j := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have h (i j : Fin n) : x i * ((A i j + A j i) / 2) * x j =
      (1/2:ℝ)*(x i*A i j*x j + x i*A j i*x j) := by ring
  simp_rw [h, ← Finset.mul_sum, Finset.sum_add_distrib]
  rw [hr]
  ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
