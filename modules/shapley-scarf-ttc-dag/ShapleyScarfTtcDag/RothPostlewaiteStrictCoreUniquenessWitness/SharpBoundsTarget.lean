import ShapleyScarfTtcDag.Specs
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.GroupTheory.Perm.Finite

open scoped Classical

namespace ShapleyScarfTtcDag.RothPostlewaiteStrictCoreUniquenessWitness


private theorem stablePermutationSet {n : ℕ} (R : Finset (Fin n)) (next : Fin n → Fin n)
    (hR : R.Nonempty) (hnext : ∀ j, next j ∈ R) :
    ∃ C : Finset (Fin n), C.Nonempty ∧ C ⊆ R ∧
      (∀ j ∈ C, next j ∈ C) ∧ C.image next = C := by
  classical
  let good (C : Finset (Fin n)) := C.Nonempty ∧ ∀ j ∈ C, next j ∈ C
  let choices := R.powerset.filter good
  obtain ⟨C, hC, hmin⟩ := Finset.exists_min_image choices Finset.card
    ⟨R, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _), hR, fun j _ => hnext j⟩⟩
  obtain ⟨hCR, hCn, hclosed⟩ := Finset.mem_filter.mp hC
  have hsub : C.image next ⊆ C := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    exact hclosed i hi
  have hIsGood : good (C.image next) :=
    ⟨hCn.image _, fun j hj => Finset.mem_image_of_mem _ (hsub hj)⟩
  refine ⟨C, hCn, Finset.mem_powerset.mp hCR, hclosed, Finset.eq_of_subset_of_card_le hsub ?_⟩
  exact hmin _ (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
    (hsub.trans (Finset.mem_powerset.mp hCR)), hIsGood⟩)
theorem roth_postlewaite_uniq_ok : ShapleyScarfTtcDag.Specs.RothPostlewaiteStrictCoreUniquenessWitnessSpec := by
  classical
  intro n rk σ₁ σ₂ hn hc₁ hc₂
  have agree (R : Finset (Fin n)) :
      (∀ i ∈ R, σ₁ i ∈ R) → (∀ i ∈ R, σ₂ i ∈ R) → ∀ i ∈ R, σ₁ i = σ₂ i := by
    induction R using Finset.strongInductionOn with
    | _ R ih =>
      intro h₁ h₂ i hi
      have hR : R.Nonempty := ⟨i, hi⟩
      choose next hnext hmin using (fun j : Fin n => Finset.exists_min_image R (rk j) hR)
      obtain ⟨C, hC, hCR, hmap, him⟩ := stablePermutationSet R next hR hnext
      let f (j : ↥C) : ↥C := ⟨next j, hmap j j.2⟩
      have hinj : Set.InjOn next (C : Set (Fin n)) :=
        Finset.card_image_iff.mp (congrArg Finset.card him)
      have hf : Function.Bijective f := by
        constructor
        · intro x y h
          exact Subtype.ext (hinj x.2 y.2 (congrArg Subtype.val h))
        · intro k
          have hm : (k : Fin n) ∈ C.image next := him.symm ▸ k.2
          obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hm
          exact ⟨⟨j, hj⟩, Subtype.ext he⟩
      let e : Equiv.Perm (↥C) := Equiv.ofBijective f hf
      let τ := Equiv.Perm.ofSubtype e
      have hτ (j : Fin n) (hj : j ∈ C) : τ j = next j :=
        Equiv.Perm.ofSubtype_apply_of_mem e hj
      have hτC (j : Fin n) (hj : j ∈ C) : τ j ∈ C := hτ j hj ▸ hmap j hj
      have hfix₁ : ∀ j ∈ C, τ j = σ₁ j := hc₁ C τ hC hτC (fun j hj => by
        rw [hτ j hj]
        exact hmin j _ (h₁ j (hCR hj)))
      have hfix₂ : ∀ j ∈ C, τ j = σ₂ j := hc₂ C τ hC hτC (fun j hj => by
        rw [hτ j hj]
        exact hmin j _ (h₂ j (hCR hj)))
      by_cases hiC : i ∈ C
      · exact (hfix₁ i hiC).symm.trans (hfix₂ i hiC)
      · have hsmall : R \ C ⊂ R := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, ?_⟩
          intro he
          obtain ⟨j, hj⟩ := hC
          exact (Finset.mem_sdiff.mp (he.symm ▸ hCR hj)).2 hj
        have hkeep (σ : Equiv.Perm (Fin n)) (hσ : ∀ j ∈ R, σ j ∈ R)
            (hfix : ∀ j ∈ C, τ j = σ j) : ∀ j ∈ R \ C, σ j ∈ R \ C := by
          intro j hj
          have hj' := Finset.mem_sdiff.mp hj
          refine Finset.mem_sdiff.mpr ⟨hσ j hj'.1, ?_⟩
          intro hc
          have hm : j ∈ C := by
            simpa only [Equiv.symm_apply_apply] using
              Equiv.Perm.perm_symm_on_of_perm_on_finite (f := σ)
                (p := (· ∈ C)) (fun k hk => hfix k hk ▸ hτC k hk) hc
          exact hj'.2 hm
        exact ih _ hsmall (hkeep σ₁ h₁ hfix₁) (hkeep σ₂ h₂ hfix₂) i
          (Finset.mem_sdiff.mpr ⟨hi, hiC⟩)
  apply Equiv.ext
  intro i
  exact agree Finset.univ (fun j _ => Finset.mem_univ _) (fun j _ => Finset.mem_univ _) i
    (Finset.mem_univ _)

end ShapleyScarfTtcDag.RothPostlewaiteStrictCoreUniquenessWitness
