import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Selberg Eigenvalue Ladder: 3/16 < 975/4096 < 1/4
CrowdSharp Structural Lemma `lemma-lang-kim-sarnak-beats-selberg-3-16` (Langlands Program — `summit-langlands-functoriality-automorphic-modularity`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-lang-kim-sarnak-beats-selberg-3-16`. -/
def lang_kim_sarnak_beats_selberg_3_16 : Prop :=
  (3 : ℝ) / 16 < (975 : ℝ) / 4096 ∧ (975 : ℝ) / 4096 < (1 : ℝ) / 4

theorem target_lemma : lang_kim_sarnak_beats_selberg_3_16 := by
  norm_num [lang_kim_sarnak_beats_selberg_3_16]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
