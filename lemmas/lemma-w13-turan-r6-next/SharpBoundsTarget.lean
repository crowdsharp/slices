import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- Complete 6-Partite Turán Edges t₆(6n) at n=4 -/
noncomputable def lemma_w13_turan_r6_next_spec : Prop :=
  (15 * ((4 : ℝ) ^ 2)) = (240 : ℝ)

theorem target_lemma : lemma_w13_turan_r6_next_spec := by
  norm_num [lemma_w13_turan_r6_next_spec]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
