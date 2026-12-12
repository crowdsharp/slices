import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.lemma_statement : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_statement := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-geom-systolic-loewner-vs-pu-ordering`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-geom-systolic-loewner-vs-pu-ordering/ (exclude .lake/) -/



/-!
# Pu ℝℙ² Systolic Constant 2/π vs. Loewner Torus Constant √3/2 Rational Enclosure (2/π < 3/4 < √3/2)
CrowdSharp Stage 0 structural lemma `lemma-geom-systolic-loewner-vs-pu-ordering` feeding `summit-systolic-curvature-geometry`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-geom-systolic-loewner-vs-pu-ordering`. -/
def lemma_statement : Prop :=
  ∀ p : ℝ, (314 : ℝ) / 100 < p → (2 : ℝ) / p < (3 : ℝ) / 4 ∧ ((3 : ℝ) / 4) ^ 2 < (3 : ℝ) / 4

theorem target_lemma : lemma_statement := by
  intro p hp
  have hp0 : 0 < p := by linarith only [hp]
  refine ⟨(div_lt_iff₀ hp0).2 ?_, by norm_num⟩
  linarith only [hp]

end SharpBounds


namespace CrowdSharp.Lemmas

theorem target_lemma : SharpBounds.lemma_statement := SharpBounds.target_lemma

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
