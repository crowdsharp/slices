import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- Möbius Ladder M_n First Zagreb Index M₁(M_n) at n=4 -/
noncomputable def lemma_w13_mobius_zagreb1_next_spec : Prop :=
  (18 * (4 : ℝ)) = (72 : ℝ)

theorem target_lemma : lemma_w13_mobius_zagreb1_next_spec := by
  norm_num [lemma_w13_mobius_zagreb1_next_spec]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
