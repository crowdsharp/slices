import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith


namespace CrowdSharp.Lemmas

/-- Discrete Hardy p=2 Telescoping Step: 2 A_k a_k - A_k² ≤ ... -/
noncomputable def lemma_discrete_hardy_p2_telescoping_spec : Prop :=
  ∀ u v : ℝ, 2 * u * v ≤ u ^ 2 / 2 + 2 * v ^ 2

theorem target_lemma : lemma_discrete_hardy_p2_telescoping_spec := by
  intro u v
  nlinarith only [sq_nonneg (u-2*v)]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
