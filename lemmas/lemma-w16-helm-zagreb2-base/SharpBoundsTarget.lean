import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- Helm Graph H_n Second Zagreb Index M₂(H_n) Base n=3 -/
noncomputable def lemma_w16_helm_zagreb2_base_spec : Prop :=
  (4 * ((3 : ℝ) ^ 2) + 20 * (3 : ℝ)) = (96 : ℝ)

theorem target_lemma : lemma_w16_helm_zagreb2_base_spec := by
  norm_num [lemma_w16_helm_zagreb2_base_spec]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
