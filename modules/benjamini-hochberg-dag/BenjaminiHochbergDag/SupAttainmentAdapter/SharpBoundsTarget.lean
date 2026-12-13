import BenjaminiHochbergDag.Specs
import Mathlib.Data.Finset.Lattice.Fold

open scoped Classical

namespace BenjaminiHochbergDag.SupAttainmentAdapter


theorem sup_attainment_ok : BenjaminiHochbergDag.Specs.SupAttainmentAdapterSpec := by
  classical
  intro m hm α P hpos
  let f (k : ℕ) := if k ≤ (Finset.univ.filter
    (fun j : Fin m => P j ≤ ((k : ℝ) / (m : ℝ)) * α)).card then k else 0
  have hne : (Finset.Icc 1 m).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hm⟩⟩
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup _ hne f
  change Specs.bhRejectCount α P = f k at hk
  dsimp only [f] at hk
  split at hk
  · rename_i h
    simpa only [hk] using h
  · omega

end BenjaminiHochbergDag.SupAttainmentAdapter
