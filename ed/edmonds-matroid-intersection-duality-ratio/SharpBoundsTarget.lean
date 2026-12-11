import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Real.Basic

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Edmonds Two-Matroid Intersection Weak-Duality Ratio (|I| ≤ C · (r₁(U) + r₂(E \ U)), C = 1) (`edmonds-matroid-intersection-duality-ratio`):
    Exact sharp constant C = 1 in Edmonds's 1970 Two-Matroid Intersection Duality. -/
def EdmondsMatroidIntersectionDualityRatioBound (C : ℝ) : Prop :=
  1 ≤ C ∧
  ∀ (n : ℕ) (r₁ r₂ : Finset (Fin n) → ℕ) (I U : Finset (Fin n)),
    (∀ A B : Finset (Fin n), A ⊆ B → r₁ A ≤ r₁ B ∧ r₁ B ≤ r₁ A + (B \ A).card) →
    (∀ A B : Finset (Fin n), A ⊆ B → r₂ A ≤ r₂ B ∧ r₂ B ≤ r₂ A + (B \ A).card) →
    r₁ I = I.card → r₂ I = I.card →
    (I.card : ℝ) ≤ C * ((r₁ U + r₂ (Finset.univ \ U) : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : EdmondsMatroidIntersectionDualityRatioBound (1) := by
  refine ⟨le_rfl, ?_⟩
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
  rw [one_mul]
  exact_mod_cast (show I.card ≤ r₁ U + r₂ (Finset.univ \ U) by omega)
end SharpBounds

#print axioms SharpBounds.target_bound
