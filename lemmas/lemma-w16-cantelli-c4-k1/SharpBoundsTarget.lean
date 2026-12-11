import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- Scaled Cantelli Tail 1/(1 + 4k²) at k=1 -/
noncomputable def lemma_w16_cantelli_c4_k1_spec : Prop :=
  ((1 : ℝ) / (1 + 4 * ((1 : ℝ) ^ 2))) = (1 : ℝ) / (5 : ℝ)

theorem target_lemma : lemma_w16_cantelli_c4_k1_spec := by
  norm_num [lemma_w16_cantelli_c4_k1_spec]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
