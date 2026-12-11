import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Shannon Fat-Triangle Chromatic Index Identity (3k Pairwise-Incident Edges at Max Degree Δ = 2k Force χ' = 3Δ/2) (`lemma-shannon-fat-triangle-pairwise-intersecting`): Proves by pigeonhole on 3 vertices that no two non-loop edges on Fin 3 can be vertex-disjoint (2 + 2 > 3), forcing every matching in a 3-vertex multigraph to have size ≤ 1 and achieving Shannon's 3Δ/2 bound with equality. -/
def lemma_shannon_fat_triangle_pairwise_intersecting_spec : Prop :=
  ∀ (e1 e2 : Finset (Fin 3)),
    e1.card = 2 → e2.card = 2 → (e1 ∩ e2).Nonempty

theorem target_lemma : lemma_shannon_fat_triangle_pairwise_intersecting_spec := by
  intro a b ha hb
  apply Finset.inter_nonempty_of_card_lt_card_add_card (Finset.subset_univ a) (Finset.subset_univ b)
  rw [ha, hb, Finset.card_univ, Fintype.card_fin]
  decide

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
