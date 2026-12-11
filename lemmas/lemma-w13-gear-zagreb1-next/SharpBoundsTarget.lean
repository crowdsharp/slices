import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- Gear Graph G_n First Zagreb Index M₁(G_n) at n=4 -/
noncomputable def lemma_w13_gear_zagreb1_next_spec : Prop :=
  ((4 : ℝ) ^ 2 + 13 * (4 : ℝ)) = (68 : ℝ)

theorem target_lemma : lemma_w13_gear_zagreb1_next_spec := by
  norm_num [lemma_w13_gear_zagreb1_next_spec]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
