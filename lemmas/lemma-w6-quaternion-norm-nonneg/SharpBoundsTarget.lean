/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w6_quaternion_norm_nonneg_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w6_quaternion_norm_nonneg_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w6-quaternion-norm-nonneg`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w6-quaternion-norm-nonneg/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Classical ∀n Capstone Lemma — Quaternion Norm Nonnegativity (a₁² + a₂² + a₃² + a₄² ≥ 0) (`lemma-w6-quaternion-norm-nonneg`):
    Verifies positivity of the Euclidean 4-square norm. -/
def lemma_w6_quaternion_norm_nonneg_spec : Prop :=
  ∀ (a1 a2 a3 a4 : ℝ), 0 ≤ a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2

theorem target_lemma : lemma_w6_quaternion_norm_nonneg_spec := by
  intro a b c d
  positivity

#print axioms target_lemma

end CrowdSharp.Lemmas
