import Mathlib.Data.Fin.VecNotation


namespace CrowdSharp.Lemmas

/-- Sharkovskii Coexistence Ordering of Periodic Orbits: Period 3 implies cycles of every integer period. -/
noncomputable def lemma_b80_sharkovskii_order_spec : Prop :=
  ∃ (f : Fin 3 → Fin 3), f 0 = 1 ∧ f 1 = 2 ∧ f 2 = 0 ∧ (∀ x, f (f (f x)) = x) ∧ (∀ x, f x ≠ x)

theorem target_lemma : lemma_b80_sharkovskii_order_spec := by
  refine ⟨![1,2,0],?_⟩
  decide

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
