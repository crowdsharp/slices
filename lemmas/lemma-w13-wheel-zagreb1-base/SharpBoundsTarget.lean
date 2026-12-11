import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- Wheel Graph W_n First Zagreb Index M₁(W_n) Base n=3 -/
noncomputable def lemma_w13_wheel_zagreb1_base_spec : Prop :=
  ((3 : ℝ) * ((3 : ℝ) + 9)) = (36 : ℝ)

theorem target_lemma : lemma_w13_wheel_zagreb1_base_spec := by
  norm_num [lemma_w13_wheel_zagreb1_base_spec]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
