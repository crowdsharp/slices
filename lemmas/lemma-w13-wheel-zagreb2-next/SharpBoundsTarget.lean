import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- Wheel Graph W_n Second Zagreb Index M₂(W_n) at n=4 -/
noncomputable def lemma_w13_wheel_zagreb2_next_spec : Prop :=
  (3 * (4 : ℝ) * ((4 : ℝ) + 3)) = (84 : ℝ)

theorem target_lemma : lemma_w13_wheel_zagreb2_next_spec := by
  norm_num [lemma_w13_wheel_zagreb2_next_spec]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
