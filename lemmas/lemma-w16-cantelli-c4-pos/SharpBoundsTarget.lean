import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace CrowdSharp.Lemmas

/-- Scaled Cantelli Tail 1/(1 + 4k²) > 0 -/
noncomputable def lemma_w16_cantelli_c4_pos_spec : Prop :=
  ∀ n : ℕ, 0 < ((1 : ℝ) / (1 + 4 * ((n : ℝ) ^ 2)))

theorem target_lemma : lemma_w16_cantelli_c4_pos_spec := by
  intro n
  positivity

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
