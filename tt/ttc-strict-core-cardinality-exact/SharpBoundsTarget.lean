/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.TtcStrictCoreCardinalityExactBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : TtcStrictCoreCardinalityExactBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under tt/ttc-strict-core-cardinality-exact/ (exclude .lake/) -/

import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Perm
import Mathlib.Basic.Real.Basic
import Mathlib.Order.WellFounded
import Mathlib.Data.Fintype.Powerset

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Roth–Postlewaite Strict-Core Cardinality of Any Strict-Preference Housing Market (|Core_strict| ≤ C = 1) (`ttc-strict-core-cardinality-exact`):
    Exact upper bound C = 1 on the cardinality of the strict core in any strict-preference Shapley-Scarf market. -/
def TtcStrictCoreCardinalityExactBound (C : ℝ) : Prop :=
  1 ≤ C ∧
  ∀ (n : ℕ) (rk : Fin n → Equiv.Perm (Fin n)),
    1 ≤ n →
    (((Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
      ∀ (S : Finset (Fin n)) (τ : Equiv.Perm (Fin n)),
        S.Nonempty → (∀ i ∈ S, τ i ∈ S) →
        (∀ i ∈ S, rk i (τ i) ≤ rk i (σ i)) → (∀ i ∈ S, τ i = σ i))).card : ℕ) : ℝ) ≤ C

private def clears {α : Type*} (R : Finset α) (f : α → α) : Prop :=
  Set.MapsTo f R R ∧ Set.InjOn f R

private def inCore {α : Type*} [DecidableEq α] (rank : α → α → ℕ)
    (R : Finset α) (f : α → α) : Prop :=
  clears R f ∧ ∀ S : Finset α, S ⊆ R → ∀ g : α → α,
    clears S g → (∀ i ∈ S, rank i (g i) ≤ rank i (f i)) → Set.EqOn g f S

private theorem clears_surj {α : Type*} [DecidableEq α] {R : Finset α}
    {f : α → α} (hf : clears R f) : Set.SurjOn f R R := by
  have hEq : R.image f = R := Finset.eq_of_subset_of_card_le
    (Finset.image_subset_iff.mpr (fun _ hi => hf.1 hi))
    (Finset.card_image_of_injOn hf.2).ge
  intro y hy
  have hym : y ∈ R.image f := by rw [hEq]; exact hy
  exact Finset.mem_image.mp hym

private theorem maps_diff {α : Type*} [DecidableEq α] {S C : Finset α}
    {f : α → α} (hCS : C ⊆ S) (hS : clears S f) (hC : clears C f) :
    Set.MapsTo f (S \ C : Finset α) (S \ C : Finset α) := by
  intro i hi
  obtain ⟨hiS, hiC⟩ := Finset.mem_sdiff.mp hi
  refine Finset.mem_sdiff.mpr ⟨hS.1 hiS, fun h => ?_⟩
  obtain ⟨j, hjC, hj⟩ := clears_surj hC h
  exact hiC (hS.2 (hCS hjC) hiS hj ▸ hjC)

private theorem restrict_clears {α : Type*} {S C : Finset α} {f : α → α}
    (hCS : C ⊆ S) (hS : clears S f) (hf : Set.MapsTo f C C) : clears C f :=
  ⟨hf, fun a ha b hb h => hS.2 (hCS ha) (hCS hb) h⟩

private theorem exists_minimal_closed {α : Type*} [DecidableEq α]
    (R : Finset α) (f : α → α) (hR : R.Nonempty) (hf : Set.MapsTo f R R) :
    ∃ C : Finset α, C.Nonempty ∧ C ⊆ R ∧ clears C f := by
  classical
  let P := R.powerset.filter (fun C : Finset α => C.Nonempty ∧ Set.MapsTo f C C)
  have hRP : R ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (fun _ h => h), hR, hf⟩
  obtain ⟨C, hCP, hmin⟩ := Finset.exists_min_image P Finset.card ⟨R, hRP⟩
  obtain ⟨hCR, hC, hmap⟩ := Finset.mem_filter.mp hCP
  have hCR' := Finset.mem_powerset.mp hCR
  have hsub : C.image f ⊆ C := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
    exact hmap hi
  have hmem : C.image f ∈ P := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hsub.trans hCR'), hC.image _, ?_⟩
    intro i hi
    exact Finset.mem_image_of_mem f (hsub hi)
  exact ⟨C, hC, hCR', hmap, Finset.card_image_iff.mp
    (le_antisymm (Finset.card_le_card hsub) (hmin _ hmem))⟩

private theorem core_exists_unique_on {α : Type*} [DecidableEq α]
    (rank : α → α → ℕ) (hrank : ∀ i, Function.Injective (rank i)) (R : Finset α) :
    ∃ f : α → α, inCore rank R f ∧ ∀ g : α → α, inCore rank R g → Set.EqOn g f R := by
  classical
  refine Finset.strongInductionOn R ?_
  · intro R ih
    by_cases hR : R.Nonempty
    · have hbest (i : α) : ∃ j ∈ R, ∀ k ∈ R, rank i j ≤ rank i k :=
        Finset.exists_min_image R (rank i) hR
      choose best hbestmem hbetter using hbest
      obtain ⟨C, hC, hCR, hclearC⟩ := exists_minimal_closed R best hR (fun i _ => hbestmem i)
      have hlt : R \ C ⊂ R := by
        apply Finset.ssubset_iff_subset_ne.mpr
        refine ⟨Finset.sdiff_subset, fun he => ?_⟩
        obtain ⟨i, hi⟩ := hC
        exact (Finset.mem_sdiff.mp (he.symm ▸ hCR hi)).2 hi
      obtain ⟨small, hsmall, hunique⟩ := ih (R \ C) hlt
      let f (i : α) := if i ∈ C then best i else small i
      have fC {i : α} (hi : i ∈ C) : f i = best i := if_pos hi
      have fD {i : α} (hi : i ∉ C) : f i = small i := if_neg hi
      have hmap {i : α} (hi : i ∈ R) : f i ∈ R := by
        by_cases hiC : i ∈ C
        · rw [fC hiC]
          exact hCR (hclearC.1 hiC)
        · rw [fD hiC]
          exact (Finset.mem_sdiff.mp (hsmall.1.1 (Finset.mem_sdiff.mpr ⟨hi, hiC⟩))).1
      have hf_inv {i : α} (hi : i ∈ R) : f i ∈ C ↔ i ∈ C := by
        by_cases hiC : i ∈ C
        · exact ⟨fun _ => hiC, fun _ => (fC hiC).symm ▸ hclearC.1 hiC⟩
        · have h := (Finset.mem_sdiff.mp (hsmall.1.1 (Finset.mem_sdiff.mpr ⟨hi, hiC⟩))).2
          simp [hiC, fD hiC, h]
      refine ⟨f, ⟨⟨fun _ hi => hmap hi, ?_⟩, ?_⟩, ?_⟩
      · intro i hi j hj hij
        have hiff : i ∈ C ↔ j ∈ C := (hf_inv hi).symm.trans (hij ▸ hf_inv hj)
        by_cases hiC : i ∈ C
        · have hjC := hiff.mp hiC
          exact hclearC.2 hiC hjC ((fC hiC).symm.trans (hij.trans (fC hjC)))
        · have hjC := mt hiff.mpr hiC
          exact hsmall.1.2 (Finset.mem_sdiff.mpr ⟨hi, hiC⟩)
            (Finset.mem_sdiff.mpr ⟨hj, hjC⟩) ((fD hiC).symm.trans (hij.trans (fD hjC)))
      · intro S hSR g hg hpref
        have hagree {i : α} (hi : i ∈ S) (hiC : i ∈ C) : g i = best i := by
          apply hrank i
          have h := hpref i hi
          rw [fC hiC] at h
          exact h.antisymm (hbetter i (g i) (hSR (hg.1 hi)))
        have hsub : S ∩ C ⊆ S := Finset.inter_subset_left
        have hcap : clears (S ∩ C) g :=
          restrict_clears hsub hg (by
            intro i hi
            obtain ⟨hiS, hiC⟩ := Finset.mem_inter.mp hi
            exact Finset.mem_inter.mpr ⟨hg.1 hiS, hagree hiS hiC ▸ hclearC.1 hiC⟩)
        have hdiff : clears (S \ C) g := by
          have h := maps_diff hsub hg hcap
          rw [Finset.sdiff_inter_self_left] at h
          exact restrict_clears Finset.sdiff_subset hg h
        have hdR : S \ C ⊆ R \ C := fun i hi =>
          let ⟨hiS, hiC⟩ := Finset.mem_sdiff.mp hi
          Finset.mem_sdiff.mpr ⟨hSR hiS, hiC⟩
        have hr := hsmall.2 (S \ C) hdR g hdiff (fun i hi => by
          obtain ⟨hiS, hiC⟩ := Finset.mem_sdiff.mp hi
          exact fD hiC ▸ hpref i hiS)
        intro i hi
        by_cases hic : i ∈ C
        · exact (hagree hi hic).trans (fC hic).symm
        · exact (hr (Finset.mem_sdiff.mpr ⟨hi, hic⟩)).trans (fD hic).symm
      · intro g hg
        have hagree := hg.2 C hCR best hclearC
          (fun i hi => hbetter i (g i) (hg.1.1 (hCR hi)))
        have hgC := restrict_clears hCR hg.1 (fun i hi => hagree hi ▸ hclearC.1 hi)
        have hd := restrict_clears Finset.sdiff_subset hg.1 (maps_diff hCR hg.1 hgC)
        have hs : inCore rank (R \ C) g :=
          ⟨hd, fun S hS => hg.2 S (hS.trans Finset.sdiff_subset)⟩
        intro i hi
        by_cases hic : i ∈ C
        · exact (hagree hic).symm.trans (fC hic).symm
        · exact (hunique g hs (Finset.mem_sdiff.mpr ⟨hi, hic⟩)).trans (fD hic).symm
    · exact ⟨id, ⟨⟨fun _ hi => hi, fun _ _ _ _ h => h⟩,
        fun _ hS _ _ _ i hi => (hR ⟨i, hS hi⟩).elim⟩,
        fun _ _ i hi => (hR ⟨i, hi⟩).elim⟩

private theorem core_iff_perm {n : ℕ} (rk : Fin n → Equiv.Perm (Fin n))
    (f : Equiv.Perm (Fin n)) :
    inCore (fun i j => (rk i j).val) Finset.univ f ↔
      ∀ (S : Finset (Fin n)) (g : Equiv.Perm (Fin n)), S.Nonempty →
        (∀ i ∈ S, g i ∈ S) → (∀ i ∈ S, rk i (g i) ≤ rk i (f i)) →
        (∀ i ∈ S, g i = f i) := by
  constructor
  · intro h S g _ hmap hpref i hi
    exact h.2 S (Finset.subset_univ _) g ⟨hmap, g.injective.injOn⟩ hpref hi
  · intro h
    refine ⟨⟨fun _ _ => Finset.mem_univ _, f.injective.injOn⟩, ?_⟩
    intro S _ g hg hpref i hi
    classical
    let extend (j : Fin n) := if j ∈ S then g j else j
    have hext : Function.Injective extend := by
      intro a b he
      by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
      · exact hg.2 ha hb (by simpa [extend, ha, hb] using he)
      · exact (hb (show b ∈ S from (show g a = b by simpa [extend, ha, hb] using he) ▸ hg.1 ha)).elim
      · exact (ha (show a ∈ S from (show g b = a by simpa [extend, ha, hb] using he.symm) ▸ hg.1 hb)).elim
      · simpa [extend, ha, hb] using he
    let tau := Equiv.ofBijective extend ⟨hext, Finite.surjective_of_injective hext⟩
    have ht (j : Fin n) (hj : j ∈ S) : tau j = g j := if_pos hj
    have ha := h S tau ⟨i, hi⟩
      (fun j hj => (ht j hj).symm ▸ hg.1 hj)
      (fun j hj => (ht j hj).symm ▸ hpref j hj)
    exact (ht i hi).symm.trans (ha i hi)

example : ∃ f : Unit → Unit, inCore (fun _ _ => 0) Finset.univ f :=
  (core_exists_unique_on (fun _ _ => 0) (fun _ a b _ => Subsingleton.elim a b) Finset.univ).imp
    (fun _ h => h.1)

private theorem ttc_core_exists_unique :
  -- Formalizes Shapley-Scarf (1974) & Roth-Postlewaite (1977) Strict-Core Existence & Uniqueness under strict rankings rank i h in Fin n (0 = best!):
  ∀ (n : ℕ) (rk : Fin n → Equiv.Perm (Fin n)),
    1 ≤ n →
    ∃! σ : Equiv.Perm (Fin n),
      ∀ (S : Finset (Fin n)) (τ : Equiv.Perm (Fin n)),
        S.Nonempty →
        (∀ i ∈ S, τ i ∈ S) →
        (∀ i ∈ S, rk i (τ i) ≤ rk i (σ i)) →
        (∀ i ∈ S, τ i = σ i)

:= by
  intro n rk _
  have hr (i : Fin n) : Function.Injective (fun j => (rk i j).val) :=
    fun _ _ h => (rk i).injective (Fin.ext h)
  obtain ⟨f, hf, hu⟩ := core_exists_unique_on _ hr Finset.univ
  have hi : Function.Injective f := fun _ _ h =>
    hf.1.2 (Finset.mem_univ _) (Finset.mem_univ _) h
  let sigma := Equiv.ofBijective f ⟨hi, Finite.surjective_of_injective hi⟩
  refine ⟨sigma, (core_iff_perm rk sigma).mp hf, fun g hg => ?_⟩
  apply Equiv.ext
  intro i
  exact hu g ((core_iff_perm rk g).mpr hg) (Finset.mem_univ i)

theorem target_bound : TtcStrictCoreCardinalityExactBound 1 := by
  refine ⟨le_rfl, ?_⟩
  intro n rk hn
  obtain ⟨f, hf, hu⟩ := ttc_core_exists_unique n rk hn
  have h : Finset.univ.filter (fun g : Equiv.Perm (Fin n) =>
      ∀ (S : Finset (Fin n)) (τ : Equiv.Perm (Fin n)), S.Nonempty →
        (∀ i ∈ S, τ i ∈ S) → (∀ i ∈ S, rk i (τ i) ≤ rk i (g i)) →
        (∀ i ∈ S, τ i = g i)) = {f} := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨hu g, fun he => he.symm ▸ hf⟩
  rw [h, Finset.card_singleton]
  exact le_rfl

end SharpBounds
#print axioms SharpBounds.target_bound
