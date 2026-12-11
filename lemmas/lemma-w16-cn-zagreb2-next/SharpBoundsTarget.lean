import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- Cycle Graph C_n Second Zagreb Index M₂(C_n) n=4 -/
noncomputable def lemma_w16_cn_zagreb2_next_spec : Prop :=
  (4 * (4 : ℝ)) = (16 : ℝ)

theorem target_lemma : lemma_w16_cn_zagreb2_next_spec := by
  norm_num [lemma_w16_cn_zagreb2_next_spec]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
