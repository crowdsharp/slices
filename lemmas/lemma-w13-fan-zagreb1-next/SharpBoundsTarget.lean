import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- Fan Graph F_n First Zagreb Index M₁(F_n) at n=4 -/
noncomputable def lemma_w13_fan_zagreb1_next_spec : Prop :=
  ((4 : ℝ) ^ 2 + 9 * (4 : ℝ) - 10) = (42 : ℝ)

theorem target_lemma : lemma_w13_fan_zagreb1_next_spec := by
  norm_num [lemma_w13_fan_zagreb1_next_spec]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
