/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_machin_rational_tangent_quadrupling_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_machin_rational_tangent_quadrupling_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-machin-rational-tangent-quadrupling`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-machin-rational-tangent-quadrupling/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Machin Tangent Quadrupling Rational Identity (t = 1/5 ⟹ t₂ = 2t/(1−t²) = 5/12, t₄ = 2t₂/(1−t₂²) = 120/119, (t₄ − 1/239)/(1 + t₄/239) = 1) (`lemma-machin-rational-tangent-quadrupling`): Verifies the exact rational tangent-addition chain 1/5 → 5/12 → 120/119 → (120·239 − 119)/(119·239 + 120) = 28561/28561 = 1 = tan(π/4)! -/
def lemma_machin_rational_tangent_quadrupling_spec : Prop :=
  let t1 : ℝ := 1 / 5
  let t2 : ℝ := 2 * t1 / (1 - t1 ^ 2)
  let t4 : ℝ := 2 * t2 / (1 - t2 ^ 2)
  t2 = 5 / 12 ∧ t4 = 120 / 119 ∧ (t4 - 1 / 239) / (1 + t4 * (1 / 239)) = 1

theorem target_lemma : lemma_machin_rational_tangent_quadrupling_spec := by
  norm_num [lemma_machin_rational_tangent_quadrupling_spec]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
