import Mathlib.Data.Int.Basic

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Positive Responsiveness Lifting Lemma (f(v) ≥ 0 & v ≤ w & v ≠ w ⟹ f(w) = 1) (`lemma-mays-positive-responsiveness-monotone`): Verifies stability of +1 victory across multi-voter upward shifts: once a single voter flip breaks a 0 tie to +1, any additional upward shifts keep f ≥ 0 and therefore maintain f = +1. -/
def lemma_mays_positive_responsiveness_monotone_spec : Prop :=
  ∀ (n : ℕ) (f : (Fin n → ℤ) → ℤ),
    (∀ v w : Fin n → ℤ, (∀ i, v i ≤ w i) → (∃ i, v i < w i) → 0 ≤ f v → f w = 1) →
    ∀ u v w : Fin n → ℤ,
      f u = 0 → (∀ i, u i ≤ v i) → (∃ i, u i < v i) → (∀ i, v i ≤ w i) →
      f w = 1

theorem target_lemma : lemma_mays_positive_responsiveness_monotone_spec := by
  intro n f respond u v w zero le1 strict le2
  obtain ⟨i,hi⟩ := strict
  exact respond u w (fun j => by have := le1 j; have := le2 j; omega) ⟨i,by have := le2 i; omega⟩ (by omega)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
