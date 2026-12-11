import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- Gear Graph G_n Second Zagreb Index M₂(G_n) n=4 -/
noncomputable def lemma_w16_gear_zagreb2_next_spec : Prop :=
  (3 * ((4 : ℝ) ^ 2) + 12 * (4 : ℝ)) = (96 : ℝ)

theorem target_lemma : lemma_w16_gear_zagreb2_next_spec := by
  norm_num [lemma_w16_gear_zagreb2_next_spec]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
