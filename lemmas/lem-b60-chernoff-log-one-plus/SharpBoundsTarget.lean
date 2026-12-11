import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith

namespace CrowdSharp.Lemmas

/-- Elementary Log Domination: 1 - x ≤ exp(-x) for Birthday & Geometric Tails -/
noncomputable def lem_b60_chernoff_log_one_plus_spec : Prop :=
  ∀ x : ℝ, 1 - x ≤ Real.exp (-x)

theorem target_lemma : lem_b60_chernoff_log_one_plus_spec := by
  intro x
  linarith [Real.add_one_le_exp (-x)]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
