import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- Möbius Ladder M_n First Zagreb Index M₁(M_n) Base n=3 -/
noncomputable def lemma_w13_mobius_zagreb1_base_spec : Prop :=
  (18 * (3 : ℝ)) = (54 : ℝ)

theorem target_lemma : lemma_w13_mobius_zagreb1_base_spec := by
  norm_num [lemma_w13_mobius_zagreb1_base_spec]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
