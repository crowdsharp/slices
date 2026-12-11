import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- Prism Graph Y_n First Zagreb Index M₁(Y_n) Base n=3 -/
noncomputable def lemma_w13_prism_zagreb1_base_spec : Prop :=
  (18 * (3 : ℝ)) = (54 : ℝ)

theorem target_lemma : lemma_w13_prism_zagreb1_base_spec := by
  norm_num [lemma_w13_prism_zagreb1_base_spec]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
