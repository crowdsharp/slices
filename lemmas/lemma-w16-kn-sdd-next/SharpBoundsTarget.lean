import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- Complete Graph K_n Symmetric Division Deg SDD(K_n) n=4 -/
noncomputable def lemma_w16_kn_sdd_next_spec : Prop :=
  ((4 : ℝ) * ((4 : ℝ) - 1)) = (12 : ℝ)

theorem target_lemma : lemma_w16_kn_sdd_next_spec := by
  unfold lemma_w16_kn_sdd_next_spec
  norm_num

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
