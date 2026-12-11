import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Inv

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lang_gl3_kms_beats_convexity : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lang_gl3_kms_beats_convexity := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-lang-gl3-kms-beats-convexity`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-lang-gl3-kms-beats-convexity/ (exclude .lake/) -/



/-!
# GL₃ Level Subconvexity Saving: 11/16 < 3/4 (KMS 2022 Beats 3/4 Convexity by 1/16)
CrowdSharp Structural Lemma `lemma-lang-gl3-kms-beats-convexity` (Langlands Program — `summit-gl3-subconvexity`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-lang-gl3-kms-beats-convexity`. -/
def lang_gl3_kms_beats_convexity : Prop :=
  (11 : ℝ) / 16 < (3 : ℝ) / 4 ∧ (3 : ℝ) / 4 - (11 : ℝ) / 16 = (1 : ℝ) / 16

theorem target_lemma : lang_gl3_kms_beats_convexity := by
  unfold lang_gl3_kms_beats_convexity
  norm_num

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
