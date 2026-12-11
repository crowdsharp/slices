import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace CrowdSharp.Lemmas

/-- Fourth-Moment Concentration Tail 1/(1 + k⁴) ≤ 1 -/
noncomputable def lemma_w16_moment_tail_k4_le_1_spec : Prop :=
  ∀ n : ℕ, ((1 : ℝ) / (1 + ((n : ℝ) ^ 4))) ≤ 1

theorem target_lemma : lemma_w16_moment_tail_k4_le_1_spec := by
  intro n
  apply (div_le_iff₀ (by positivity)).2
  simp only [one_mul]
  exact le_add_of_nonneg_right (by positivity)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
