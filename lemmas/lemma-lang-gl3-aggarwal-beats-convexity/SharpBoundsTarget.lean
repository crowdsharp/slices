import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# GL₃ t-Aspect Subconvexity Saving: 3/5 < 3/4 (Aggarwal 2021 Beats Phragmén–Lindelöf Convexity)
CrowdSharp Structural Lemma `lemma-lang-gl3-aggarwal-beats-convexity` (Langlands Program — `summit-gl3-subconvexity`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-lang-gl3-aggarwal-beats-convexity`. -/
def lang_gl3_aggarwal_beats_convexity : Prop :=
  (3 : ℝ) / 5 < (3 : ℝ) / 4 ∧ (3 : ℝ) / 4 - (3 : ℝ) / 5 = (3 : ℝ) / 20

theorem target_lemma : lang_gl3_aggarwal_beats_convexity := by
  norm_num [lang_gl3_aggarwal_beats_convexity]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
