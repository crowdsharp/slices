/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.lemma_statement : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_statement := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-opt-john-simplex-vs-cube-dilation-gap`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-opt-john-simplex-vs-cube-dilation-gap/ (exclude .lake/) -/

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Non-Symmetric Simplex Dilation d¹ vs. Symmetric Cube Dilation d^{1/2} Ratio (d¹ / d^{1/2} = d^{1/2} ≥ 1 for All d ≥ 1, Strict for d ≥ 2)
CrowdSharp Stage 0 structural lemma `lemma-opt-john-simplex-vs-cube-dilation-gap` feeding `summit-john-maximal-volume-ellipsoid`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-opt-john-simplex-vs-cube-dilation-gap`. -/
def lemma_statement : Prop :=
  (((1 : ℝ) - (1 : ℝ) / 2 = (1 : ℝ) / 2)) ∧ (∀ sd : ℝ, 1 < sd → sd < sd ^ 2)

theorem target_lemma : lemma_statement := by
  refine ⟨by norm_num, ?_⟩
  intro s hs
  nlinarith only [mul_pos (lt_trans zero_lt_one hs) (sub_pos.mpr hs)]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_lemma
