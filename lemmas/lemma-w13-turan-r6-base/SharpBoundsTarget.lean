import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- Complete 6-Partite Turán Edges t₆(6n) Base n=3 -/
noncomputable def lemma_w13_turan_r6_base_spec : Prop :=
  (15 * ((3 : ℝ) ^ 2)) = (135 : ℝ)

theorem target_lemma : lemma_w13_turan_r6_base_spec := by
  norm_num [lemma_w13_turan_r6_base_spec]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
