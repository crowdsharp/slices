import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- Complete 16-Partite Turán Edges t_16(16n) Base n=2 -/
noncomputable def lemma_w16_turan_r16_base_spec : Prop :=
  ((120 : ℝ) * ((2 : ℝ) ^ 2)) = (480 : ℝ)

theorem target_lemma : lemma_w16_turan_r16_base_spec := by
  norm_num [lemma_w16_turan_r16_base_spec]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
