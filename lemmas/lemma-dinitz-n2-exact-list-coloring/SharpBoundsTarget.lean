import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Non-Mathlib Landmark Lemma — Base Case n = 2 of Dinitz's Conjecture (Every 2×2 Grid of Size-2 Lists Has a Partial Latin Completion) (`lemma-dinitz-n2-exact-list-coloring`):
    Proves directly that any 2×2 array of 2-element color lists admits a valid Latin selection. -/
def lemma_dinitz_n2_exact_list_coloring_spec : Prop :=
  ∀ (L : Fin 2 → Fin 2 → Finset ℕ),
    (∀ i j, 2 ≤ (L i j).card) →
    ∃ c : Fin 2 → Fin 2 → ℕ,
      (∀ i j, c i j ∈ L i j) ∧
      (∀ i j₁ j₂, j₁ ≠ j₂ → c i j₁ ≠ c i j₂) ∧
      (∀ i₁ i₂ j, i₁ ≠ i₂ → c i₁ j ≠ c i₂ j)

private def CycleLists (A B C D : Finset ℕ) : Prop :=
  ∃ a b c d : ℕ, a ∈ A ∧ b ∈ B ∧ c ∈ C ∧ d ∈ D ∧
    a ≠ b ∧ b ≠ c ∧ c ≠ d ∧ d ≠ a

private theorem chooseOther (A : Finset ℕ) (hA : 2 ≤ A.card) (x : ℕ) :
    ∃ a ∈ A, a ≠ x := by
  by_contra! h
  have subset : A ⊆ {x} := by
    intro a ha
    simpa using h a ha
  have size := Finset.card_le_card subset
  simp only [Finset.card_singleton] at size
  omega

private theorem cycleFromDifference {A B C D : Finset ℕ}
    (hB : 2 ≤ B.card) (hC : 2 ≤ C.card) (hD : 2 ≤ D.card)
    {a : ℕ} (ha : a ∈ A) (hab : a ∉ B) : CycleLists A B C D := by
  obtain ⟨d, hd, hda⟩ := chooseOther D hD a
  obtain ⟨c, hc, hcd⟩ := chooseOther C hC d
  obtain ⟨b, hb, hbc⟩ := chooseOther B hB c
  exact ⟨a, b, c, d, ha, hb, hc, hd,
    fun e => hab (e ▸ hb), hbc, hcd, hda⟩

private theorem cycleRotate {A B C D : Finset ℕ} (h : CycleLists B C D A) :
    CycleLists A B C D := by
  rcases h with ⟨b, c, d, a, hb, hc, hd, ha, hbc, hcd, hda, hab⟩
  exact ⟨a, b, c, d, ha, hb, hc, hd, hab, hbc, hcd, hda⟩

private theorem cycleFlip {A B C D : Finset ℕ} (h : CycleLists B A D C) :
    CycleLists A B C D := by
  rcases h with ⟨b, a, d, c, hb, ha, hd, hc, hba, had, hdc, hcb⟩
  exact ⟨a, b, c, d, ha, hb, hc, hd, hba.symm, hcb.symm, hdc.symm, had.symm⟩

private theorem cycleFromUnequal {A B C D : Finset ℕ}
    (hA : 2 ≤ A.card) (hB : 2 ≤ B.card) (hC : 2 ≤ C.card) (hD : 2 ≤ D.card)
    (hne : A ≠ B) : CycleLists A B C D := by
  by_cases h : A ⊆ B
  · have hn : ¬ B ⊆ A := fun hs => hne (Finset.Subset.antisymm h hs)
    simp only [Finset.subset_iff, not_forall, not_imp] at hn
    obtain ⟨a, ha, hab⟩ := hn
    exact cycleFlip (cycleFromDifference hA hD hC ha hab)
  · simp only [Finset.subset_iff, not_forall, not_imp] at h
    obtain ⟨a, ha, hab⟩ := h
    exact cycleFromDifference hB hC hD ha hab

private theorem cycleLists {A B C D : Finset ℕ}
    (hA : 2 ≤ A.card) (hB : 2 ≤ B.card) (hC : 2 ≤ C.card) (hD : 2 ≤ D.card) :
    CycleLists A B C D := by
  by_cases hab : A = B
  · by_cases hbc : B = C
    · by_cases hcd : C = D
      · subst D
        subst C
        subst B
        obtain ⟨a, ha, _⟩ := chooseOther A hA 0
        obtain ⟨b, hb, hba⟩ := chooseOther A hA a
        exact ⟨a, b, a, b, ha, hb, ha, hb, hba.symm, hba, hba.symm, hba⟩
      · exact cycleRotate (cycleRotate (cycleFromUnequal hC hD hA hB hcd))
    · exact cycleRotate (cycleFromUnequal hB hC hD hA hbc)
  · exact cycleFromUnequal hA hB hC hD hab

theorem target_lemma : lemma_dinitz_n2_exact_list_coloring_spec := by
  intro L h
  obtain ⟨a, b, c, d, ha, hb, hc, hd, hab, hbc, hcd, hda⟩ :=
    cycleLists (h 0 0) (h 0 1) (h 1 1) (h 1 0)
  let color (i j : Fin 2) : ℕ :=
    if i = 0 then (if j = 0 then a else b) else (if j = 0 then d else c)
  refine ⟨color, ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [color, ha, hb, hc, hd]
  · intro i j k hjk
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      norm_num at hjk <;> norm_num [color, hab, hab.symm, hcd, hcd.symm]
  · intro i k j hik
    fin_cases i <;> fin_cases k <;> fin_cases j <;>
      norm_num at hik <;> norm_num [color, hbc, hbc.symm, hda, hda.symm]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
