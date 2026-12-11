import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace CrowdSharp.Lemmas

/-- Fourth-Moment Concentration Tail 1/(1 + k⁴) > 0 -/
noncomputable def lemma_w16_moment_tail_k4_pos_spec : Prop :=
  ∀ n : ℕ, 0 < ((1 : ℝ) / (1 + ((n : ℝ) ^ 4)))

theorem target_lemma : lemma_w16_moment_tail_k4_pos_spec := by
  intro n
  positivity

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
