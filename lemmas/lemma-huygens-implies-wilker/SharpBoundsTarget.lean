import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith


namespace CrowdSharp.Lemmas

/-- Huygens ⇒ Wilker via AM-GM: 2u + v ≥ 3 ⇒ u² + v ≥ 2 -/
noncomputable def lemma_huygens_implies_wilker_spec : Prop :=
  ∀ u v : ℝ, 3 ≤ 2 * u + v → 2 ≤ u ^ 2 + v

theorem target_lemma : lemma_huygens_implies_wilker_spec := by
  intro u v h
  nlinarith only [h, sq_nonneg (u-1)]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
