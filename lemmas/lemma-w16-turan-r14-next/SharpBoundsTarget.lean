import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- Complete 14-Partite Turán Edges t_14(14n) n=3 -/
noncomputable def lemma_w16_turan_r14_next_spec : Prop :=
  ((91 : ℝ) * ((3 : ℝ) ^ 2)) = (819 : ℝ)

theorem target_lemma : lemma_w16_turan_r14_next_spec := by
  norm_num [lemma_w16_turan_r14_next_spec]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
