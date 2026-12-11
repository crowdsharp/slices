import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- Fan Graph F_n First Zagreb Index M₁(F_n) Base n=3 -/
noncomputable def lemma_w13_fan_zagreb1_base_spec : Prop :=
  ((3 : ℝ) ^ 2 + 9 * (3 : ℝ) - 10) = (26 : ℝ)

theorem target_lemma : lemma_w13_fan_zagreb1_base_spec := by
  norm_num [lemma_w13_fan_zagreb1_base_spec]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
