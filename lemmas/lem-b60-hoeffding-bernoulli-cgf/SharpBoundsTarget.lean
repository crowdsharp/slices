import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace CrowdSharp.Lemmas

/-- Hoeffding's Lemma on [0, 1] via Second-Derivative Bound ≤ 1/4 -/
noncomputable def lem_b60_hoeffding_bernoulli_cgf_spec : Prop :=
  ∀ p : ℝ, 0 ≤ p → p ≤ 1 → p * (1 - p) ≤ (1 : ℝ) / 4

theorem target_lemma : lem_b60_hoeffding_bernoulli_cgf_spec := by
  intro p _ _
  nlinarith [sq_nonneg (p - 1/2)]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
