import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- Complete Graph K_n Symmetric Division Deg SDD(K_n) Base n=3 -/
noncomputable def lemma_w16_kn_sdd_base_spec : Prop :=
  ((3 : ℝ) * ((3 : ℝ) - 1)) = (6 : ℝ)

theorem target_lemma : lemma_w16_kn_sdd_base_spec := by
  unfold lemma_w16_kn_sdd_base_spec
  norm_num

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
