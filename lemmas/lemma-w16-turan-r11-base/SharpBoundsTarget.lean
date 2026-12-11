import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- Complete 11-Partite Turán Edges t_11(11n) Base n=2 -/
noncomputable def lemma_w16_turan_r11_base_spec : Prop :=
  ((55 : ℝ) * ((2 : ℝ) ^ 2)) = (220 : ℝ)

theorem target_lemma : lemma_w16_turan_r11_base_spec := by
  norm_num [lemma_w16_turan_r11_base_spec]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
