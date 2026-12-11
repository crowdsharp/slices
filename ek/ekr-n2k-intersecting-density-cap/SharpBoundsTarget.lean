import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Erdős–Ko–Rado Balanced n = 2k Maximum Intersecting Density (|F| / C(2k, k) ≤ C = 1/2) (`ekr-n2k-intersecting-density-cap`):
    Exact sharp density cap C = 1/2 for intersecting k-uniform families on a 2k-element ground set. -/
def EkrN2kIntersectingDensityCapBound (C : ℝ) : Prop :=
  ∀ (k : ℕ) (F : Finset (Finset (Fin (2 * k)))),
    1 ≤ k →
    (∀ A ∈ F, A.card = k) →
    (∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty) →
    (F.card : ℝ) ≤ C * (Nat.choose (2 * k) k : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : EkrN2kIntersectingDensityCapBound (1/2) := by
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
  have hc' : (F.card : ℝ) + F.card ≤ Nat.choose (2*k) k := by exact_mod_cast hc
  linarith
end SharpBounds

#print axioms SharpBounds.target_bound
