import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

namespace CrowdSharp.Lemmas

/-- Fourth-Moment Concentration Tail 1/(1 + k⁴) Antitonicity -/
noncomputable def lemma_w16_moment_tail_k4_anti_spec : Prop :=
  ∀ n : ℕ, ((1 : ℝ) / (1 + (((n + 1 : ℕ) : ℝ) ^ 4))) ≤ ((1 : ℝ) / (1 + ((n : ℝ) ^ 4)))

theorem target_lemma : lemma_w16_moment_tail_k4_anti_spec := by
  intro n
  apply one_div_le_one_div_of_le (by positivity)
  gcongr
  exact_mod_cast Nat.le_succ n

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
