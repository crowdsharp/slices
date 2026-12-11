import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith


namespace CrowdSharp.Lemmas

/-- Logistic Quadratic Ceiling: x(1-x) ≤ 1/4 on [0, 1] -/
noncomputable def lem_b62_logistic_quad_max_spec : Prop :=
  ∀ x : ℝ, x * (1 - x) ≤ (1 : ℝ) / 4

theorem target_lemma : lem_b62_logistic_quad_max_spec := by
  intro x
  nlinarith only [sq_nonneg (x-1/2)]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
