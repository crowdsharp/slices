import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- Complete 14-Partite Turán Edges t_14(14n) Base n=2 -/
noncomputable def lemma_w16_turan_r14_base_spec : Prop :=
  ((91 : ℝ) * ((2 : ℝ) ^ 2)) = (364 : ℝ)

theorem target_lemma : lemma_w16_turan_r14_base_spec := by
  norm_num [lemma_w16_turan_r14_base_spec]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
