import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- Complete 10-Partite Turán Edges t_10(10n) Base n=2 -/
noncomputable def lemma_w16_turan_r10_base_spec : Prop :=
  ((45 : ℝ) * ((2 : ℝ) ^ 2)) = (180 : ℝ)

theorem target_lemma : lemma_w16_turan_r10_base_spec := by
  norm_num [lemma_w16_turan_r10_base_spec]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
