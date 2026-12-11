import Mathlib.Data.Finset.Card

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Thomassen Outer-Vertex Two-Color Deletion List-Size Lemma (|L(u)| ≥ 5 ∧ |C| = 2 ⟹ |L(u) \ C| ≥ 3) (`lemma-thomassen-boundary-list-pruning-size`): Proves the list-shrinking invariant in Thomassen's chordless induction step: deleting two forbidden colors from any interior 5-list leaves an admissible boundary list of size at least 3. -/
def lemma_thomassen_boundary_list_pruning_size_spec : Prop :=
  ∀ {α : Type} [DecidableEq α] (L C : Finset α),
    5 ≤ L.card → C.card ≤ 2 → 3 ≤ (L \ C).card

theorem target_lemma : lemma_thomassen_boundary_list_pruning_size_spec := by
  intro α _ L C hL hC
  have h := Finset.card_le_card_sdiff_add_card (s := L) (t := C)
  omega

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
