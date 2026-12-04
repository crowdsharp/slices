import TwinJacobsthal.Goldbach
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Cast.Order.Ring

namespace TwinJacobsthal
open scoped BigOperators

variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

/-- Points in a finite interval that avoid every forbidden set in a sieve core. -/
def sieveSurvivors (U : Finset α) (Q : Finset ι) (bad : ι → Finset α) : Finset α :=
  U \ Q.biUnion bad

omit [DecidableEq ι] in
theorem mem_sieveSurvivors {U : Finset α} {Q : Finset ι} {bad : ι → Finset α} {x : α} :
    x ∈ sieveSurvivors U Q bad ↔ x ∈ U ∧ ∀ p ∈ Q, x ∉ bad p := by
  simp [sieveSurvivors]

omit [DecidableEq ι] in
/-- A larger core leaves fewer survivors. -/
theorem sieveSurvivors_antitone {U : Finset α} {Q₁ Q₂ : Finset ι}
    {bad : ι → Finset α} (hQ : Q₁ ⊆ Q₂) :
    sieveSurvivors U Q₂ bad ⊆ sieveSurvivors U Q₁ bad := by
  intro x hx
  obtain ⟨hxU, hxQ⟩ := mem_sieveSurvivors.mp hx
  exact mem_sieveSurvivors.mpr ⟨hxU, fun p hp => hxQ p (hQ hp)⟩

/-- Points lost beyond Q₁ lie in tail forbidden sets, counted on the smaller core Q₂. -/
theorem sieveSurvivors_removed_subset {U : Finset α} {P Q₁ Q₂ : Finset ι}
    {bad : ι → Finset α} (h21 : Q₂ ⊆ Q₁) :
    sieveSurvivors U Q₁ bad \ sieveSurvivors U P bad ⊆
      (P \ Q₁).biUnion (fun p => sieveSurvivors U Q₂ bad ∩ bad p) := by
  intro x hx
  obtain ⟨hx1, hxnot⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨hxU, hxQ⟩ := mem_sieveSurvivors.mp hx1
  have hxP : x ∈ P.biUnion bad := by
    by_contra hn
    exact hxnot (Finset.mem_sdiff.mpr ⟨hxU, hn⟩)
  obtain ⟨p, hp, hxp⟩ := Finset.mem_biUnion.mp hxP
  exact Finset.mem_biUnion.mpr ⟨p,
    Finset.mem_sdiff.mpr ⟨hp, fun hp1 => hxQ p hp1 hxp⟩,
    Finset.mem_inter.mpr ⟨sieveSurvivors_antitone h21 hx1, hxp⟩⟩

/-- The finite two-core union bound, before any residue-count estimates. -/
theorem twoLevel_sieve_card {U : Finset α} {P Q₁ Q₂ : Finset ι}
    {bad : ι → Finset α} (h21 : Q₂ ⊆ Q₁) :
    (sieveSurvivors U Q₁ bad).card ≤ (sieveSurvivors U P bad).card +
      ∑ p ∈ P \ Q₁, (sieveSurvivors U Q₂ bad ∩ bad p).card := by
  have hsub := Finset.card_le_card (sieveSurvivors_removed_subset (U := U) (P := P) (bad := bad) h21)
  have hunion : ((P \ Q₁).biUnion
      (fun p => sieveSurvivors U Q₂ bad ∩ bad p)).card ≤
      ∑ p ∈ P \ Q₁, (sieveSurvivors U Q₂ bad ∩ bad p).card := Finset.card_biUnion_le
  have hdiff := Finset.card_le_card_sdiff_add_card
    (s := sieveSurvivors U Q₁ bad) (t := sieveSurvivors U P bad)
  omega

/-- Substitute rational lower and upper estimates into the finite two-core bound. -/
theorem twoLevel_sieve_lower_bound {U : Finset α} {P Q₁ Q₂ : Finset ι}
    {bad : ι → Finset α} (h21 : Q₂ ⊆ Q₁) {A : ℚ} {B : ι → ℚ}
    (hcore : A ≤ (sieveSurvivors U Q₁ bad).card)
    (htail : ∀ p ∈ P \ Q₁, ((sieveSurvivors U Q₂ bad ∩ bad p).card : ℚ) ≤ B p) :
    A - ∑ p ∈ P \ Q₁, B p ≤ (sieveSurvivors U P bad).card := by
  have hcard : ((sieveSurvivors U Q₁ bad).card : ℚ) ≤
      (sieveSurvivors U P bad).card +
        ∑ p ∈ P \ Q₁, ((sieveSurvivors U Q₂ bad ∩ bad p).card : ℚ) := by
    exact_mod_cast twoLevel_sieve_card (U := U) (P := P) (bad := bad) h21
  have hsum := Finset.sum_le_sum htail
  linarith

/-- The strict form retains the strict discrepancy estimate needed for cutoff rounding. -/
theorem twoLevel_sieve_lower_bound_strict {U : Finset α} {P Q₁ Q₂ : Finset ι}
    {bad : ι → Finset α} (h21 : Q₂ ⊆ Q₁) {A : ℚ} {B : ι → ℚ}
    (hcore : A < (sieveSurvivors U Q₁ bad).card)
    (htail : ∀ p ∈ P \ Q₁, ((sieveSurvivors U Q₂ bad ∩ bad p).card : ℚ) ≤ B p) :
    A - ∑ p ∈ P \ Q₁, B p < (sieveSurvivors U P bad).card := by
  have hbound := twoLevel_sieve_lower_bound h21 (le_refl
    ((sieveSurvivors U Q₁ bad).card : ℚ)) htail
  linarith

/-- The density-and-error expression used by the revised manuscript. -/
theorem twoLevel_sieve_density_strict {U : Finset α} {P Q₁ Q₂ : Finset ι}
    {bad : ι → Finset α} (h21 : Q₂ ⊆ Q₁)
    {L rho₂ rhoMid E₁ E₂ : ℚ} {density weight : ι → ℚ}
    (hcore : L * rho₂ * rhoMid - E₁ < (sieveSurvivors U Q₁ bad).card)
    (htail : ∀ p ∈ P \ Q₁, ((sieveSurvivors U Q₂ bad ∩ bad p).card : ℚ) ≤
      L * rho₂ * density p + E₂ * weight p) :
    L * rho₂ * (rhoMid - ∑ p ∈ P \ Q₁, density p) -
      (E₁ + E₂ * ∑ p ∈ P \ Q₁, weight p) < (sieveSurvivors U P bad).card := by
  have h := twoLevel_sieve_lower_bound_strict h21 hcore htail
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h
  convert h using 1
  ring

/-- An empty full sieve turns the strict survivor estimate into a cutoff inequality. -/
theorem twoLevel_sieve_vanishing_bound {U : Finset α} {P Q₁ Q₂ : Finset ι}
    {bad : ι → Finset α} (h21 : Q₂ ⊆ Q₁)
    (hz : sieveSurvivors U P bad = ∅)
    {L rho₂ rhoMid E₁ E₂ : ℚ} {density weight : ι → ℚ}
    (hcore : L * rho₂ * rhoMid - E₁ < (sieveSurvivors U Q₁ bad).card)
    (htail : ∀ p ∈ P \ Q₁, ((sieveSurvivors U Q₂ bad ∩ bad p).card : ℚ) ≤
      L * rho₂ * density p + E₂ * weight p) :
    L * rho₂ * (rhoMid - ∑ p ∈ P \ Q₁, density p) <
      E₁ + E₂ * ∑ p ∈ P \ Q₁, weight p := by
  have h := twoLevel_sieve_density_strict h21 hcore htail
  rw [hz, Finset.card_empty, Nat.cast_zero] at h
  linarith

end TwinJacobsthal
