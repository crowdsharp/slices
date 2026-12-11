import Mathlib.Data.Finset.Card


namespace CrowdSharp.Lemmas

/-- Finite Pigeonhole Principle on Fiber Cardinalities. -/
noncomputable def lemma_comb_pigeonhole_finset_spec : Prop :=
  ∀ (A B : Finset ℕ) (f : ℕ → ℕ), (∀ a ∈ A, f a ∈ B) → B.card < A.card → ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ f x = f y

theorem target_lemma : lemma_comb_pigeonhole_finset_spec := by
  intro A B f hf h
  exact Finset.exists_ne_map_eq_of_card_lt_of_maps_to h hf

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
