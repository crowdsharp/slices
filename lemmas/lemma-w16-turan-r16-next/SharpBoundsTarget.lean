import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- Complete 16-Partite Turán Edges t_16(16n) n=3 -/
noncomputable def lemma_w16_turan_r16_next_spec : Prop :=
  ((120 : ℝ) * ((3 : ℝ) ^ 2)) = (1080 : ℝ)

theorem target_lemma : lemma_w16_turan_r16_next_spec := by
  norm_num [lemma_w16_turan_r16_next_spec]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
