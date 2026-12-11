import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- Wheel Graph W_n Second Zagreb Index M₂(W_n) Base n=3 -/
noncomputable def lemma_w13_wheel_zagreb2_base_spec : Prop :=
  (3 * (3 : ℝ) * ((3 : ℝ) + 3)) = (54 : ℝ)

theorem target_lemma : lemma_w13_wheel_zagreb2_base_spec := by
  norm_num [lemma_w13_wheel_zagreb2_base_spec]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
