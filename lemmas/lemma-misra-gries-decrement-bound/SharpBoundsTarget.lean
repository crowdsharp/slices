import Mathlib.Algebra.BigOperators.Fin

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Misra–Gries (k + 1)-Distinct Tuple Decrement Conservation (`lemma-misra-gries-decrement-bound`): Standalone conservation lemma proving that deleting D groups of k + 1 distinct items from stream counts f_i reduces any item's count by at most ‖f‖₁ / (k + 1). -/
def lemma_misra_gries_decrement_bound_spec : Prop :=
  ∀ (U k D : ℕ) (f r d : Fin U → ℕ),
    (∀ i : Fin U, d i ≤ D ∧ r i + d i = f i) →
    (∑ i : Fin U, r i) + (k + 1) * D = (∑ i : Fin U, f i) →
    ∀ i : Fin U, (k + 1) * (f i - r i) ≤ ∑ j : Fin U, f j

theorem target_lemma : lemma_misra_gries_decrement_bound_spec := by
  intro U k D f r d h ht i
  obtain ⟨hd,he⟩ := h i
  have sub : f i-r i=d i := by omega
  rw [sub,←ht]
  exact (Nat.mul_le_mul_left _ hd).trans (Nat.le_add_left _ _)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
