import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Erdős–Ko–Rado Boundary Case n = 2k Complement-Pairing Bound (|F| ≤ C(2k, k) / 2 = C(2k−1, k−1)) (`lemma-ekr-complement-pairing-n-eq-2k`): When n = 2k, no intersecting family can contain both a k-set A and its disjoint k-element complement Aᶜ, immediately proving 2|F| ≤ C(2k, k) = 2 C(2k−1, k−1). -/
def lemma_ekr_complement_pairing_n_eq_2k_spec : Prop :=
  ∀ (k : ℕ) (F : Finset (Finset (Fin (2 * k)))),
    1 ≤ k →
    (∀ A ∈ F, A.card = k) →
    (∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty) →
    2 * F.card ≤ Nat.choose (2 * k) k

theorem target_lemma : lemma_ekr_complement_pairing_n_eq_2k_spec := by
  intro k F hk hsize hmeet
  let G := F.image fun A => Aᶜ
  have hd : Disjoint F G := by
    apply Finset.disjoint_left.mpr
    intro A hA hG
    obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hG
    obtain ⟨v,hv⟩ := hmeet _ hA _ hB
    exact (Finset.mem_compl.mp (Finset.mem_inter.mp hv).1) (Finset.mem_inter.mp hv).2
  have hsub : F ∪ G ⊆ Finset.univ.powersetCard k := by
    intro A hA
    refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
    rcases Finset.mem_union.mp hA with ha | ha
    · exact hsize _ ha
    · obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp ha
      rw [Finset.card_compl, Fintype.card_fin, hsize _ hB]
      omega
  have hcard : G.card = F.card := Finset.card_image_of_injective _ compl_injective
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hd,hcard,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin] at hc
  omega

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
