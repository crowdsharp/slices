import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Card

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Edmonds Matroid Intersection Weak Duality (|I| ≤ r₁(U) + r₂(E \ U) for Every I ∈ I₁ ∩ I₂ and U ⊆ E) (`lemma-edmonds-matroid-weak-duality`): If r_k(I) = |I| with unit-step increments, then every subset A ⊆ I also satisfies r_k(A) = |A| ≤ r_k(U) whenever A ⊆ U; splitting I = (I ∩ U) ⊔ (I ∩ (E \ U)) proves |I| ≤ r₁(U) + r₂(E \ U). -/
def lemma_edmonds_matroid_weak_duality_spec : Prop :=
  ∀ (n : ℕ) (r₁ r₂ : Finset (Fin n) → ℕ) (I U : Finset (Fin n)),
    (∀ A B : Finset (Fin n), A ⊆ B → r₁ A ≤ r₁ B ∧ r₁ B ≤ r₁ A + (B \ A).card) →
    (∀ A B : Finset (Fin n), A ⊆ B → r₂ A ≤ r₂ B ∧ r₂ B ≤ r₂ A + (B \ A).card) →
    r₁ I = I.card → r₂ I = I.card →
    I.card ≤ r₁ U + r₂ (Finset.univ \ U)

theorem target_lemma : lemma_edmonds_matroid_weak_duality_spec := by
  intro n r₁ r₂ I U h₁ h₂ i₁ i₂
  have hereditary (r : Finset (Fin n) → ℕ)
      (h : ∀ A B, A ⊆ B → r A ≤ r B ∧ r B ≤ r A + (B \ A).card)
      (hi : r I = I.card) (A : Finset (Fin n)) (ha : A ⊆ I) : A.card ≤ r A := by
    have hu := (h A I ha).2
    rw [hi, Finset.card_sdiff_of_subset ha] at hu
    have := Finset.card_le_card ha
    omega
  have a := hereditary r₁ h₁ i₁ (I ∩ U) Finset.inter_subset_left
  have b := hereditary r₂ h₂ i₂ (I \ U) Finset.sdiff_subset
  have c := (h₁ (I ∩ U) U Finset.inter_subset_right).1
  have d := (h₂ (I \ U) (Finset.univ \ U) (by intro i hi; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hi).2⟩)).1
  have z := Finset.card_sdiff_add_card_inter I U
  omega

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
