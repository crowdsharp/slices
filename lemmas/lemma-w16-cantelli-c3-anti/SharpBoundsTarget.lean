import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace CrowdSharp.Lemmas

/-- Scaled Cantelli Tail 1/(1 + 3k²) Antitonicity -/
noncomputable def lemma_w16_cantelli_c3_anti_spec : Prop :=
  ∀ n : ℕ, ((1 : ℝ) / (1 + 3 * (((n + 1 : ℕ) : ℝ) ^ 2))) ≤ ((1 : ℝ) / (1 + 3 * ((n : ℝ) ^ 2)))

theorem target_lemma : lemma_w16_cantelli_c3_anti_spec := by
  intro n
  apply one_div_le_one_div_of_le (by positivity)
  push_cast
  nlinarith only [Nat.cast_nonneg (α:=ℝ) n]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
