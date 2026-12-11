import Mathlib.Combinatorics.SetFamily.HarrisKleitman
import Mathlib.Data.Fintype.Fin

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Kleitman Upward-Closed Set-Family Positive Correlation (2^n |𝒜 ∩ ℬ| ≥ |𝒜| · |ℬ|) (`lemma-kleitman-upward-closed-intersection`): Boolean indicator specialization of Harris–FKG: any two monotone increasing properties on n bits intersect at least as often as independent events. -/
def lemma_kleitman_upward_closed_intersection_spec : Prop :=
  ∀ (n : ℕ) (A B : Finset (Finset (Fin n))),
    (∀ S T : Finset (Fin n), S ∈ A → S ⊆ T → T ∈ A) →
    (∀ S T : Finset (Fin n), S ∈ B → S ⊆ T → T ∈ B) →
    A.card * B.card ≤ (2 ^ n) * (A ∩ B).card

theorem target_lemma : lemma_kleitman_upward_closed_intersection_spec := by
  intro n A B h k
  have ha : IsUpperSet (A : Set (Finset (Fin n))) := fun _ _ hst hs => h _ _ hs hst
  have hb : IsUpperSet (B : Set (Finset (Fin n))) := fun _ _ hst hs => k _ _ hs hst
  simpa using ha.le_card_inter_finset hb

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
