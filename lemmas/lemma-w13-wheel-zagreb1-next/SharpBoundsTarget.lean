import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- Wheel Graph W_n First Zagreb Index M₁(W_n) at n=4 -/
noncomputable def lemma_w13_wheel_zagreb1_next_spec : Prop :=
  ((4 : ℝ) * ((4 : ℝ) + 9)) = (52 : ℝ)

theorem target_lemma : lemma_w13_wheel_zagreb1_next_spec := by
  norm_num [lemma_w13_wheel_zagreb1_next_spec]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
