import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- Path Graph P_n First Zagreb Index M₁(P_n) Base n=3 -/
noncomputable def lemma_w16_pn_zagreb1_base_spec : Prop :=
  (4 * (3 : ℝ) - 6) = (6 : ℝ)

theorem target_lemma : lemma_w16_pn_zagreb1_base_spec := by
  norm_num [lemma_w16_pn_zagreb1_base_spec]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
