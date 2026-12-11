import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- Friendship Graph F_n First Zagreb Index M₁(F_n) at n=4 -/
noncomputable def lemma_w13_friendship_zagreb1_next_spec : Prop :=
  (4 * ((4 : ℝ) ^ 2) + 8 * (4 : ℝ)) = (96 : ℝ)

theorem target_lemma : lemma_w13_friendship_zagreb1_next_spec := by
  norm_num [lemma_w13_friendship_zagreb1_next_spec]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
