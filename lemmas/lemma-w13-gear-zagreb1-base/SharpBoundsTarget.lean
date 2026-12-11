import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- Gear Graph G_n First Zagreb Index M₁(G_n) Base n=3 -/
noncomputable def lemma_w13_gear_zagreb1_base_spec : Prop :=
  ((3 : ℝ) ^ 2 + 13 * (3 : ℝ)) = (48 : ℝ)

theorem target_lemma : lemma_w13_gear_zagreb1_base_spec := by
  norm_num [lemma_w13_gear_zagreb1_base_spec]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
