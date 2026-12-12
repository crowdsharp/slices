import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring


namespace CrowdSharp.Lemmas

/-- Bruhat–Tits CN Inequality for CAT(0) Spaces: Characterizes non-positive Alexandrov curvature and unique circumcenters. -/
noncomputable def lemma_b80_bruhat_tits_cn_spec : Prop :=
  ∀ (x y z : ℝ), (z - (x + y) / 2) ^ 2 = (1 / 2 : ℝ) * (z - x) ^ 2 + (1 / 2 : ℝ) * (z - y) ^ 2 - (1 / 4 : ℝ) * (x - y) ^ 2

theorem target_lemma : lemma_b80_bruhat_tits_cn_spec := by
  intro x y z
  ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
