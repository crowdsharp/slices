import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- Gear Graph G_n Second Zagreb Index M₂(G_n) Base n=3 -/
noncomputable def lemma_w16_gear_zagreb2_base_spec : Prop :=
  (3 * ((3 : ℝ) ^ 2) + 12 * (3 : ℝ)) = (63 : ℝ)

theorem target_lemma : lemma_w16_gear_zagreb2_base_spec := by
  norm_num [lemma_w16_gear_zagreb2_base_spec]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
