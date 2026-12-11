import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- Path Graph P_n First Zagreb Index M₁(P_n) n=4 -/
noncomputable def lemma_w16_pn_zagreb1_next_spec : Prop :=
  (4 * (4 : ℝ) - 6) = (10 : ℝ)

theorem target_lemma : lemma_w16_pn_zagreb1_next_spec := by
  norm_num [lemma_w16_pn_zagreb1_next_spec]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
