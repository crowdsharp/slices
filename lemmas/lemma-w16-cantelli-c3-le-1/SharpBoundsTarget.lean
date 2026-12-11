import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace CrowdSharp.Lemmas

/-- Scaled Cantelli Tail 1/(1 + 3k²) ≤ 1 -/
noncomputable def lemma_w16_cantelli_c3_le_1_spec : Prop :=
  ∀ n : ℕ, ((1 : ℝ) / (1 + 3 * ((n : ℝ) ^ 2))) ≤ 1

theorem target_lemma : lemma_w16_cantelli_c3_le_1_spec := by
  intro n
  apply (div_le_iff₀ (by positivity)).2
  nlinarith only [sq_nonneg (n:ℝ)]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
