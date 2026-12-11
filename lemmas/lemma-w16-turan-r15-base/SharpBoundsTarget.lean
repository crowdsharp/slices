import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- Complete 15-Partite Turán Edges t_15(15n) Base n=2 -/
noncomputable def lemma_w16_turan_r15_base_spec : Prop :=
  ((105 : ℝ) * ((2 : ℝ) ^ 2)) = (420 : ℝ)

theorem target_lemma : lemma_w16_turan_r15_base_spec := by
  norm_num [lemma_w16_turan_r15_base_spec]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
