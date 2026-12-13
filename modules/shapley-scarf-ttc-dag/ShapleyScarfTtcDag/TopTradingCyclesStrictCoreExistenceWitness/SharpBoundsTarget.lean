import ShapleyScarfTtcDag.Specs
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Find
import Mathlib.Logic.Equiv.Basic

namespace ShapleyScarfTtcDag.TopTradingCyclesStrictCoreExistenceWitness

open Finset

/- The finite cycle selector is the stable-image witness verified in module record 5436. -/

private theorem stableCycle : Specs.FiniteSubmarketTopCycleExistenceWitnessSpec := by
  classical
  intro n R next hR hnext
  let A : ℕ → Finset (Fin n) := Nat.rec R (fun _ s => s.image next)
  have hdown (k : ℕ) : A (k + 1) ⊆ A k := by
    induction k with
    | zero =>
      rintro x hx
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      exact hnext y hy
    | succ k ih => exact image_subset_image ih
  have hsub (k : ℕ) : A k ⊆ R := by
    induction k with
    | zero => exact Subset.rfl
    | succ k ih => exact (hdown k).trans ih
  have hnon (k : ℕ) : (A k).Nonempty := by
    induction k with
    | zero => exact hR
    | succ k ih => exact ih.image _
  have hex : ∃ m : ℕ, ∃ k : ℕ, (A k).card = m := ⟨R.card, 0, rfl⟩
  obtain ⟨k, hk⟩ := Nat.find_spec hex
  have hle : (A k).card ≤ (A (k + 1)).card := by
    rw [hk]
    exact Nat.find_min' hex ⟨k + 1, rfl⟩
  have hfix : (A k).image next = A k := eq_of_subset_of_card_le (hdown k) hle
  have hinj := injOn_of_card_image_eq (congrArg Finset.card hfix)
  refine ⟨A k, hnon k, hsub k, ?_, ?_⟩
  · intro i hi
    rw [← hfix]
    exact mem_image_of_mem next hi
  · exact fun i hi j hj h => hinj hi hj h

private theorem marketCore {n : ℕ} (rk : Fin n → Equiv.Perm (Fin n)) (R : Finset (Fin n)) :
    ∃ σ : Equiv.Perm (Fin n),
      (∀ i ∈ R, σ i ∈ R) ∧ (∀ i ∉ R, σ i = i) ∧
      ∀ (S : Finset (Fin n)) (τ : Equiv.Perm (Fin n)),
        S ⊆ R → (∀ i ∈ S, τ i ∈ S) → (∀ i ∈ S, rk i (τ i) ≤ rk i (σ i)) →
        ∀ i ∈ S, τ i = σ i := by
  classical
  induction R using Finset.strongInductionOn
  rename_i R ih
  by_cases hR : R.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.mp hR]
    refine ⟨Equiv.refl _, by simp, by simp, ?_⟩
    intro S τ hS _ _ i hi
    exact (notMem_empty i (hS hi)).elim
  have pick (i : Fin n) : ∃ j ∈ R, ∀ z ∈ R, rk i j ≤ rk i z :=
    exists_min_image R (fun j => rk i j) hR
  choose next hnext hbest using pick
  obtain ⟨C, hC, hCR, hclosed, hinj⟩ := stableCycle n R next hR (fun i _ => hnext i)
  let remainder := R \ C
  have hproper : remainder ⊂ R := by
    refine ⟨sdiff_subset, ?_⟩
    intro h
    obtain ⟨i, hi⟩ := hC
    exact (mem_sdiff.mp (h (hCR hi))).2 hi
  obtain ⟨σR, hσR, hfixedR, coreR⟩ := ih remainder hproper
  let cycle (x : C) : C := ⟨next x, hclosed x x.property⟩
  have hcInj : Function.Injective cycle := by
    intro x y h
    exact Subtype.ext (hinj x x.property y y.property (congrArg Subtype.val h))
  let e : Equiv.Perm C := Equiv.ofBijective cycle (Finite.injective_iff_bijective.mp hcInj)
  let σC : Equiv.Perm (Fin n) := Equiv.Perm.extendDomain e (Equiv.refl C)
  let σ := σC.trans σR
  have onCycle (i : Fin n) (hi : i ∈ C) : σ i = next i := by
    change σR (σC i) = _
    have he : σC i = next i := by
      dsimp only [σC]
      rw [Equiv.Perm.extendDomain_apply_subtype e (Equiv.refl C) hi]
      rfl
    rw [he]
    exact hfixedR _ fun h => (mem_sdiff.mp h).2 (hclosed i hi)
  have offCycle (i : Fin n) (hi : i ∉ C) : σ i = σR i := by
    change σR (σC i) = _
    dsimp only [σC]
    rw [Equiv.Perm.extendDomain_apply_not_subtype e (Equiv.refl C) hi]
  refine ⟨σ, ?_, ?_, ?_⟩
  · intro i hi
    by_cases hic : i ∈ C
    · rw [onCycle i hic]
      exact hnext i
    · rw [offCycle i hic]
      exact (mem_sdiff.mp (hσR i (mem_sdiff.mpr ⟨hi, hic⟩))).1
  · intro i hi
    rw [offCycle i (fun hc => hi (hCR hc))]
    exact hfixedR i fun h => hi (mem_sdiff.mp h).1
  · intro S τ hSR hτ hbetter
    have hfrozen (i : Fin n) (hi : i ∈ S) (hic : i ∈ C) : τ i = σ i := by
      apply (rk i).injective
      apply le_antisymm (hbetter i hi)
      rw [onCycle i hic]
      exact hbest i _ (hSR (hτ i hi))
    have hImage : (S ∩ C).image τ = S ∩ C := by
      apply eq_of_subset_of_card_le
      · intro z hz
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
        obtain ⟨hiS, hiC⟩ := mem_inter.mp hi
        refine mem_inter.mpr ⟨hτ i hiS, ?_⟩
        rw [hfrozen i hiS hiC, onCycle i hiC]
        exact hclosed i hiC
      · rw [card_image_of_injective _ τ.injective]
    have hremain (i : Fin n) (hi : i ∈ S \ C) : τ i ∈ S \ C := by
      obtain ⟨hiS, hiC⟩ := mem_sdiff.mp hi
      refine mem_sdiff.mpr ⟨hτ i hiS, ?_⟩
      intro hτC
      have h : τ i ∈ (S ∩ C).image τ := by
        rw [hImage]
        exact mem_inter.mpr ⟨hτ i hiS, hτC⟩
      obtain ⟨j, hj, he⟩ := mem_image.mp h
      exact hiC (τ.injective he ▸ (mem_inter.mp hj).2)
    have hRsub : S \ C ⊆ remainder := fun j hj =>
      mem_sdiff.mpr ⟨hSR (mem_sdiff.mp hj).1, (mem_sdiff.mp hj).2⟩
    intro i hi
    by_cases hic : i ∈ C
    · exact hfrozen i hi hic
    · rw [offCycle i hic]
      refine coreR (S \ C) τ hRsub hremain ?_ i (mem_sdiff.mpr ⟨hi, hic⟩)
      intro j hj
      obtain ⟨hjS, hjC⟩ := mem_sdiff.mp hj
      rw [← offCycle j hjC]
      exact hbetter j hjS

theorem ttc_strict_core_exist_ok : Specs.TopTradingCyclesStrictCoreExistenceWitnessSpec := by
  classical
  intro n rk _
  obtain ⟨σ, _, _, hσ⟩ := marketCore rk univ
  refine ⟨σ, ?_⟩
  intro S τ _ hτ hbetter
  exact hσ S τ (subset_univ _) hτ hbetter

#print axioms ttc_strict_core_exist_ok
end ShapleyScarfTtcDag.TopTradingCyclesStrictCoreExistenceWitness
