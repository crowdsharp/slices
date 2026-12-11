import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- Complete Graph K_n First Zagreb Index M₁(K_n) Base n=3 -/
noncomputable def lemma_w16_kn_zagreb1_base_spec : Prop :=
  ((3 : ℝ) * (((3 : ℝ) - 1) ^ 2)) = (12 : ℝ)

theorem target_lemma : lemma_w16_kn_zagreb1_base_spec := by
  unfold lemma_w16_kn_zagreb1_base_spec
  norm_num

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
