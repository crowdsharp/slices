import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- Friendship Graph F_n First Zagreb Index M₁(F_n) Base n=3 -/
noncomputable def lemma_w13_friendship_zagreb1_base_spec : Prop :=
  (4 * ((3 : ℝ) ^ 2) + 8 * (3 : ℝ)) = (60 : ℝ)

theorem target_lemma : lemma_w13_friendship_zagreb1_base_spec := by
  norm_num [lemma_w13_friendship_zagreb1_base_spec]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
