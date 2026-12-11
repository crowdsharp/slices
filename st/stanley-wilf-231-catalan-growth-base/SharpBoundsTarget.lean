import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.Hom.Set
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.StanleyWilf123CatalanGrowthBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : StanleyWilf123CatalanGrowthBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/st/stanley-wilf-231-catalan-growth-base/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Stanley–Wilf 3-Pattern Growth Base (|Av_n(π)| ≤ Cⁿ for π ∈ S₃, Catalan Base C = 4) (`stanley-wilf-231-catalan-growth-base`):
    Smallest universal exponential base C ≥ 4 such that |Av_n(123)| ≤ Cⁿ for all n ≥ 1. -/
def StanleyWilf123CatalanGrowthBound (C : ℝ) : Prop :=
  0 < C ∧
  ∀ n : ℕ, 1 ≤ n →
    ((Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
      ¬ ∃ i j k : Fin n, i < j ∧ j < k ∧ σ i < σ j ∧ σ j < σ k)).card : ℝ) ≤ C ^ n

private def minima {n : ℕ} (σ : Equiv.Perm (Fin n)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun j => ∀ i < j, σ j < σ i)

private theorem mem_minima {n : ℕ} (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    j ∈ minima σ ↔ ∀ i < j, σ j < σ i := by
  classical
  simp only [minima, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem minima_decreasing {n : ℕ} (σ : Equiv.Perm (Fin n)) {i j : Fin n}
    (hij : i < j) (hj : j ∈ minima σ) : σ j < σ i :=
  (mem_minima σ j).mp hj i hij

private theorem others_decreasing {n : ℕ} (σ : Equiv.Perm (Fin n))
    (hσ : ¬ ∃ i j k : Fin n, i < j ∧ j < k ∧ σ i < σ j ∧ σ j < σ k)
    {i j : Fin n} (hij : i < j) (hi : i ∉ minima σ) : σ j < σ i := by
  by_contra! hle
  have hij' : σ i < σ j := lt_of_le_of_ne hle (fun he => hij.ne (σ.injective he))
  have hi' : ¬ ∀ k < i, σ i < σ k := mt (mem_minima σ i).mpr hi
  push Not at hi'
  obtain ⟨k, hki, hle'⟩ := hi'
  have hk' : σ k < σ i := lt_of_le_of_ne hle' (fun he => hki.ne (σ.injective he))
  exact hσ ⟨k, i, j, hki, hij, hk', hij'⟩

private theorem decreasing_eq_on_of_image_eq {n : ℕ} (S : Finset (Fin n))
    (σ τ : Equiv.Perm (Fin n))
    (hσ : ∀ {i j}, i ∈ S → j ∈ S → i < j → σ j < σ i)
    (hτ : ∀ {i j}, i ∈ S → j ∈ S → i < j → τ j < τ i)
    (himage : S.image σ = S.image τ) (i : Fin n) (hi : i ∈ S) : σ i = τ i := by
  let f (x : S) : (Fin n)ᵒᵈ := OrderDual.toDual (σ x)
  let g (x : S) : (Fin n)ᵒᵈ := OrderDual.toDual (τ x)
  have hf : StrictMono f := fun a b hab => hσ a.property b.property hab
  have hg : StrictMono g := fun a b hab => hτ a.property b.property hab
  have heq : Set.range f = Set.range g := by
    ext y
    have hmem (π : Equiv.Perm (Fin n)) :
        y ∈ Set.range (fun x : S => OrderDual.toDual (π x)) ↔
          OrderDual.ofDual y ∈ S.image π := by
      rw [Set.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨⟨x, hx⟩, h⟩
        exact ⟨x, hx, h⟩
      · rintro ⟨x, hx, h⟩
        exact ⟨⟨x, hx⟩, h⟩
    exact (hmem σ).trans (himage ▸ (hmem τ).symm)
  exact congrFun (hf.eq_of_range_eq hg heq) ⟨i, hi⟩

private theorem image_complement {n : ℕ} (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    (Finset.univ \ S).image σ = Finset.univ \ S.image σ := by
  ext y
  simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, hx, he⟩ ⟨z, hz, hz'⟩
    exact hx (σ.injective (he.trans hz'.symm) ▸ hz)
  · intro hy
    refine ⟨σ.symm y, fun hy' => hy ⟨σ.symm y, hy', σ.apply_symm_apply y⟩, σ.apply_symm_apply y⟩

private theorem avoids_three_card_le (n : ℕ) :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
      ¬ ∃ i j k : Fin n, i < j ∧ j < k ∧ σ i < σ j ∧ σ j < σ k)).card ≤ 4 ^ n := by
  classical
  let sig (σ : Equiv.Perm (Fin n)) := (minima σ, (minima σ).image σ)
  have hcard := Finset.card_le_card_of_injOn sig (t := Finset.univ)
    (s := Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
      ¬ ∃ i j k : Fin n, i < j ∧ j < k ∧ σ i < σ j ∧ σ j < σ k))
    (fun _ _ => Finset.mem_univ _) (by
      intro σ hσ τ hτ heq
      have hσ' := (Finset.mem_filter.mp hσ).2
      have hτ' := (Finset.mem_filter.mp hτ).2
      have hset : minima σ = minima τ := congrArg Prod.fst heq
      have hvals : (minima σ).image σ = (minima σ).image τ := by
        have hraw : (minima σ).image σ = (minima τ).image τ := congrArg Prod.snd heq
        rwa [← hset] at hraw
      apply Equiv.ext
      intro i
      by_cases hi : i ∈ minima σ
      · exact decreasing_eq_on_of_image_eq (minima σ) σ τ
          (fun _ hj hij => minima_decreasing σ hij hj)
          (fun _ hj hij => minima_decreasing τ hij (hset ▸ hj)) hvals i hi
      · let S := Finset.univ \ minima σ
        have hvals' : S.image σ = S.image τ := by
          simp only [S, image_complement, hvals]
        have hmem : i ∈ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩
        exact decreasing_eq_on_of_image_eq S σ τ
          (fun hj _ hij => others_decreasing σ hσ' hij (Finset.mem_sdiff.mp hj).2)
          (fun hj _ hij => others_decreasing τ hτ' hij (hset ▸ (Finset.mem_sdiff.mp hj).2))
          hvals' i hmem)
  simpa only [Finset.card_univ, Fintype.card_prod, Fintype.card_finset, Fintype.card_fin,
    ← mul_pow, show 2 * 2 = 4 from rfl] using hcard

theorem target_bound : StanleyWilf123CatalanGrowthBound (4) := by
  classical
  refine ⟨by norm_num, ?_⟩
  intro n _
  exact_mod_cast avoids_three_card_le n

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
