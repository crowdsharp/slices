import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.lemma_statement : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_statement := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-opt-hilbert-matrix-2x2-3x3-exact-determinants`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-opt-hilbert-matrix-2x2-3x3-exact-determinants/ (exclude .lake/) -/



/-!
# Exact Cauchy Determinants of 2×2 and 3×3 Hilbert Matrices (det H₂ = 1 − 1/4 = 1/12; det H₃ = 1/2160; ‖H₂‖_∞ · ‖H₂⁻¹‖_∞ = (3/2)·18 = 27!)
CrowdSharp Stage 0 structural lemma `lemma-opt-hilbert-matrix-2x2-3x3-exact-determinants` feeding `summit-hilbert-conditioning-krylov`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-opt-hilbert-matrix-2x2-3x3-exact-determinants`. -/
def lemma_statement : Prop :=
  ((1 : ℝ) * (1 / 3) - (1 / 2) ^ 2 = 1 / 12) ∧ (((3 : ℝ) / 2) * 18 = 27)

theorem target_lemma : lemma_statement := by
  norm_num [lemma_statement]

end SharpBounds


namespace CrowdSharp.Lemmas

theorem target_lemma : SharpBounds.lemma_statement := SharpBounds.target_lemma

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
