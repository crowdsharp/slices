import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Erdős–Ko–Rado Principal Star Family {A ∈ C([n], k) : 0 ∈ A} Cardinality C(n − 1, k − 1) (`lemma-ekr-star-family-exact-cardinality`): Constructs the extremal intersecting star family fixing element 0 ∈ Fin (n + 1) and proves its cardinality equals C(n, k). -/
def lemma_ekr_star_family_exact_cardinality_spec : Prop :=
  ∀ (n k : ℕ), k ≤ n →
    let star := (Finset.univ.powersetCard (k + 1)).filter (fun A : Finset (Fin (n + 1)) => (0 : Fin (n + 1)) ∈ A)
    star.card = Nat.choose n k ∧ (∀ A ∈ star, ∀ B ∈ star, (A ∩ B).Nonempty)

theorem target_lemma : lemma_ekr_star_family_exact_cardinality_spec := by
  intro n k hk
  dsimp only
  let t : Finset (Fin (n+1)) := {0}
  constructor
  · have h := Finset.card_filter_powersetCard_subset t Finset.univ (k+1)
        (Finset.subset_univ t) (by simp [t])
    simpa [t] using h
  · intro A hA B hB
    exact ⟨0, Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hA).2, (Finset.mem_filter.mp hB).2⟩⟩

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
