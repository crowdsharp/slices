import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith.Frontend

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_b74_hadamard_gram/ -/



namespace CrowdSharp.Lemmas

/-- Hadamard Column-Norm Determinant Bound: Fundamental conditioning ceiling for matrix determinants. -/
noncomputable def lemma_b74_hadamard_gram_spec : Prop :=
  ∀ (A : Matrix (Fin 2) (Fin 2) ℝ), (A.det) ^ 2 ≤ ((A 0 0) ^ 2 + (A 1 0) ^ 2) * ((A 0 1) ^ 2 + (A 1 1) ^ 2)

theorem target_lemma : lemma_b74_hadamard_gram_spec := by
  intro A
  rw [Matrix.det_fin_two]
  nlinarith only [sq_nonneg (A 0 0*A 0 1 + A 1 0*A 1 1)]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
