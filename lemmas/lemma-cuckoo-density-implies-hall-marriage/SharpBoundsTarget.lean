import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Union

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Pseudoforest Density-to-Hall Neighborhood Condition (∀ S, |E(S)| ≤ |S| ⟹ ∀ K ⊆ E, |K| ≤ |H(K)|) (`lemma-cuckoo-density-implies-hall-marriage`): Proves the 2-line reduction from pseudoforest subgraph density (|E(S)| ≤ |S| for all S ⊆ V) to Hall's Marriage Condition on keys K ⊆ E by instantiating S := K.biUnion (fun e => {h₁ e, h₂ e}). -/
def lemma_cuckoo_density_implies_hall_marriage_spec : Prop :=
  ∀ (n m : ℕ) (h1 h2 : Fin m → Fin n),
    (∀ S : Finset (Fin n),
      (Finset.univ.filter (fun e : Fin m => h1 e ∈ S ∧ h2 e ∈ S)).card ≤ S.card) →
    ∀ K : Finset (Fin m),
      K.card ≤ (K.biUnion (fun e => ({h1 e, h2 e} : Finset (Fin n)))).card

theorem target_lemma : lemma_cuckoo_density_implies_hall_marriage_spec := by
  classical
  intro n m h1 h2 density K
  apply le_trans _ (density _)
  apply Finset.card_le_card
  intro e he
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_biUnion.mpr ⟨e,he,by simp⟩,Finset.mem_biUnion.mpr ⟨e,he,by simp⟩⟩

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
