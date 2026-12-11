import Mathlib.Data.Fintype.Card

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Cuckoo Placement Necessity Lemma (Injective Slot Assignment ⟹ Every Subset S Spans ≤ |S| Keys) (`lemma-cuckoo-orientable-implies-pseudoforest-density`): Proves that any valid collision-free Cuckoo Hashing placement σ : Fin m → Fin n maps the set of keys whose two candidate buckets both lie in S injectively into S, forcing |E(S)| ≤ |S| for every S ⊆ V. -/
def lemma_cuckoo_orientable_implies_pseudoforest_density_spec : Prop :=
  ∀ (n m : ℕ) (h1 h2 slot : Fin m → Fin n),
    Function.Injective slot →
    (∀ e : Fin m, slot e = h1 e ∨ slot e = h2 e) →
    ∀ S : Finset (Fin n),
      (Finset.univ.filter (fun e : Fin m => h1 e ∈ S ∧ h2 e ∈ S)).card ≤ S.card

theorem target_lemma : lemma_cuckoo_orientable_implies_pseudoforest_density_spec := by
  classical
  intro n m h1 h2 slot inj assigned S
  apply Finset.card_le_card_of_injOn slot _ inj.injOn
  intro e he
  obtain ⟨a,b⟩ := (Finset.mem_filter.mp he).2
  rcases assigned e with h|h <;> rwa [h]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
