import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- Fourth-Moment Concentration Tail 1/(1 + k⁴) at k=0 = 1 -/
noncomputable def lemma_w16_moment_tail_k4_k0_spec : Prop :=
  ((1 : ℝ) / (1 + ((0 : ℝ) ^ 4))) = 1

theorem target_lemma : lemma_w16_moment_tail_k4_k0_spec := by
  norm_num [lemma_w16_moment_tail_k4_k0_spec]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
