import LeviHadwigerIlluminationDag.Specs
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.Linarith

open scoped Classical

namespace LeviHadwigerIlluminationDag.DimOneIntervalTwoTranslatesEliminator


theorem d1_interval_2translates_ok : LeviHadwigerIlluminationDag.Specs.DimOneIntervalTwoTranslatesEliminatorSpec := by
  intro K hK hconv ⟨u, hu⟩
  let E : (Fin 1 → ℝ) ≃ₜ ℝ := Homeomorph.piUnique (fun _ : Fin 1 => ℝ)
  let S := E '' K
  have hE (x : Fin 1 → ℝ) : E x = x 0 := rfl
  have hScompact : IsCompact S := hK.image E.continuous
  have hSconv : Convex ℝ S := hconv.linear_image (LinearMap.proj (0 : Fin 1))
  have hne : S.Nonempty := ⟨E u, u, interior_subset hu, rfl⟩
  obtain ⟨a,ha⟩ := hScompact.exists_isLeast hne
  obtain ⟨b,hb⟩ := hScompact.exists_isGreatest hne
  have hS : S = Set.Icc a b := le_antisymm
    (fun _ hx => ⟨ha.2 hx, hb.2 hx⟩) (hSconv.ordConnected.out ha.1 hb.1)
  have hinter : E '' interior K = Set.Ioo a b := by
    rw [E.image_interior]
    change interior S = _
    rw [hS, interior_Icc]
  have hu' : E u ∈ Set.Ioo a b := hinter ▸ (show E u ∈ E '' interior K from ⟨u,hu,rfl⟩)
  have hab := hu'.1.trans hu'.2
  let step := (b-a)/3
  let t : Fin 2 → Fin 1 → ℝ := fun i _ => if i = 0 then -step else step
  refine ⟨2,t,le_rfl, ?_⟩
  intro x hx
  have hx' : E x ∈ Set.Icc a b := hS ▸ (show E x ∈ S from ⟨x,hx,rfl⟩)
  by_cases h : E x ≤ (a+b)/2
  · refine ⟨0, ?_⟩
    have hh : E (fun j => x j - t 0 j) ∈ E '' interior K := by
      rw [hinter]
      change x 0 - (-step) ∈ Set.Ioo a b
      rw [hE] at hx' h
      exact ⟨by dsimp [step]; linarith [hx'.1], by dsimp [step]; linarith [hx'.2]⟩
    exact E.injective.mem_set_image.mp hh
  · refine ⟨1, ?_⟩
    have hh : E (fun j => x j - t 1 j) ∈ E '' interior K := by
      rw [hinter]
      change x 0 - (if (1 : Fin 2) = 0 then -step else step) ∈ Set.Ioo a b
      simp only [ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
      rw [hE] at hx' h
      exact ⟨by dsimp [step]; linarith [hx'.1], by dsimp [step]; linarith [hx'.2]⟩
    exact E.injective.mem_set_image.mp hh

end LeviHadwigerIlluminationDag.DimOneIntervalTwoTranslatesEliminator
