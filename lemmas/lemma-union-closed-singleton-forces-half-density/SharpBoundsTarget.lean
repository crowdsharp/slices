import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Lemmas

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Union-Closed Singleton Witness Half-Frequency Lemma ({x} ∈ ℱ ⟹ |{A ∈ ℱ : x ∈ A}| ≥ |ℱ| / 2) (`lemma-union-closed-singleton-forces-half-density`): Proves via the injective map A ↦ A ∪ {x} on {A ∈ ℱ : x ∉ A} that any union-closed family containing a singleton {x} contains x in at least half of its member sets. -/
def lemma_union_closed_singleton_forces_half_density_spec : Prop :=
  ∀ {α : Type} [DecidableEq α] (F : Finset (Finset α)) (x : α),
    ({x} : Finset α) ∈ F →
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    F.card ≤ 2 * (F.filter (fun A => x ∈ A)).card

theorem target_lemma : lemma_union_closed_singleton_forces_half_density_spec := by
  intro α _ F x hx hUnion
  classical
  let missing := F.filter (fun A => x ∉ A)
  let containing := F.filter (fun A => x ∈ A)
  have hcount : missing.card ≤ containing.card := by
    apply Finset.card_le_card_of_injOn (fun A => insert x A)
    · intro A hA
      change A ∈ F.filter (fun A => x ∉ A) at hA
      apply Finset.mem_filter.mpr
      refine ⟨?_, Finset.mem_insert_self _ _⟩
      simpa only [Finset.singleton_union] using hUnion {x} hx A (Finset.mem_filter.mp hA).1
    · intro A hA B hB e
      change A ∈ F.filter (fun A => x ∉ A) at hA
      change B ∈ F.filter (fun A => x ∉ A) at hB
      have ee := congrArg (fun S : Finset α => S.erase x) e
      rwa [Finset.erase_insert (Finset.mem_filter.mp hA).2,
        Finset.erase_insert (Finset.mem_filter.mp hB).2] at ee
  have hsplit : containing.card + missing.card = F.card :=
    Finset.card_filter_add_card_filter_not (s := F) (p := fun A => x ∈ A)
  change F.card ≤ 2 * containing.card
  omega

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
