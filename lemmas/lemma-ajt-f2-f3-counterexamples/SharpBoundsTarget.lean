import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_ajt_f2_f3_counterexamples/ -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Alon–Jaeger–Tarsi Sharpness at p = 2 and p = 3 (Explicit Invertible 2×2 Matrices Over 𝔽₂ and 𝔽₃ Blocking All Nowhere-Zero Vectors!) (`lemma-ajt-f2-f3-counterexamples`): In 𝔽₃, any two non-zero coordinates x₀, x₁ ∈ {1, 2} are either equal (x₀ + 2x₁ = 3x₀ = 0) or opposite (x₀ + x₁ = 0), so M = [[1, 1], [1, 2]] ∈ GL₂(𝔽₃) (det = 2 − 1 = 1) sends EVERY nowhere-zero vector to a vector with a 0 coordinate! -/
def lemma_ajt_f2_f3_counterexamples_spec : Prop :=
  let M₃ : Matrix (Fin 2) (Fin 2) (ZMod 3) := !![1, 1; 1, 2]
  (Matrix.det M₃ = 1) ∧
  (∀ x : Fin 2 → ZMod 3, x 0 ≠ 0 → x 1 ≠ 0 →
    (M₃ 0 0 * x 0 + M₃ 0 1 * x 1 = 0) ∨ (M₃ 1 0 * x 0 + M₃ 1 1 * x 1 = 0))

theorem target_lemma : lemma_ajt_f2_f3_counterexamples_spec := by
  unfold lemma_ajt_f2_f3_counterexamples_spec
  intro M
  constructor
  · rw [Matrix.det_fin_two]
    decide
  · dsimp only [M]
    decide

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
