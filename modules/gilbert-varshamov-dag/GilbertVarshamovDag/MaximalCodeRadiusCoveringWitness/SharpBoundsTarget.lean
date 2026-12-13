import GilbertVarshamovDag.Specs
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset

namespace GilbertVarshamovDag.MaximalCodeRadiusCoveringWitness

open Finset

theorem maximal_code_covering_ok : Specs.MaximalCodeRadiusCoveringWitnessSpec := by
  classical
  intro q n d _ _ hd _
  let dist (x y : Fin n → Fin q) := (univ.filter (fun i : Fin n => x i ≠ y i)).card
  let valid (C : Finset (Fin n → Fin q)) := ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ dist x y
  let options := univ.filter valid
  have hopt : options.Nonempty := ⟨∅, mem_filter.mpr ⟨mem_univ _, by simp [valid]⟩⟩
  obtain ⟨C, hC, hmax⟩ := exists_max_image options Finset.card hopt
  have hv := (mem_filter.mp hC).2
  have hsym (x y : Fin n → Fin q) : dist x y = dist y x := by
    unfold dist
    rw [filter_congr (fun i _ => ne_comm)]
  refine ⟨C, hv, ?_⟩
  intro z
  change ∃ x ∈ C, dist x z < d
  by_contra! hno
  have hz : z ∉ C := by
    intro hz
    have hzdist : dist z z = 0 := by simp [dist]
    have hh := hno z hz
    rw [hzdist] at hh
    omega
  have hv' : valid (insert z C) := by
    intro x hx y hy hxy
    rcases mem_insert.mp hx with hxz | hx
    · subst x
      rcases mem_insert.mp hy with hyz | hy
      · exact (hxy hyz.symm).elim
      · rw [hsym]
        exact hno y hy
    · rcases mem_insert.mp hy with hyz | hy
      · subst y
        exact hno x hx
      · exact hv x hx y hy hxy
  have hle := hmax (insert z C) (mem_filter.mpr ⟨mem_univ _, hv'⟩)
  rw [card_insert_of_notMem hz] at hle
  omega

#print axioms maximal_code_covering_ok
end GilbertVarshamovDag.MaximalCodeRadiusCoveringWitness
