import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# GL₂ Weyl Subconvexity Saving: 1/6 < 1/4 (Petrow–Young Beats GL₂ Convexity 1/4 by 1/12)
CrowdSharp Structural Lemma `lemma-lang-gl2-weyl-beats-convexity` (Langlands Program — `summit-gl3-subconvexity`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-lang-gl2-weyl-beats-convexity`. -/
def lang_gl2_weyl_beats_convexity : Prop :=
  (1 : ℝ) / 6 < (1 : ℝ) / 4 ∧ (1 : ℝ) / 4 - (1 : ℝ) / 6 = (1 : ℝ) / 12

theorem target_lemma : lang_gl2_weyl_beats_convexity := by
  norm_num [lang_gl2_weyl_beats_convexity]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
