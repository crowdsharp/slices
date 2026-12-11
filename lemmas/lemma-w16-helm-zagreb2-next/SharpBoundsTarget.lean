import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- Helm Graph H_n Second Zagreb Index M₂(H_n) n=4 -/
noncomputable def lemma_w16_helm_zagreb2_next_spec : Prop :=
  (4 * ((4 : ℝ) ^ 2) + 20 * (4 : ℝ)) = (144 : ℝ)

theorem target_lemma : lemma_w16_helm_zagreb2_next_spec := by
  norm_num [lemma_w16_helm_zagreb2_next_spec]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
