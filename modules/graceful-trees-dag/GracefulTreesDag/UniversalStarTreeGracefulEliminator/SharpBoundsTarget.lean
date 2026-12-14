import GracefulTreesDag.Specs
import Mathlib.Logic.Equiv.Basic

open scoped Classical

namespace GracefulTreesDag.UniversalStarTreeGracefulEliminator


theorem universal_star_graceful_ok : GracefulTreesDag.Specs.UniversalStarTreeGracefulEliminatorSpec := by

  intro m adj c hstar
  let f := Equiv.swap c (0 : Fin (m+1))
  have hc : f c = 0 := Equiv.swap_apply_left _ _
  refine ⟨f, f.bijective, ?_⟩
  intro d hd hdm
  let j : Fin (m+1) := ⟨d, by omega⟩
  let v := f.symm j
  have hv : f v = j := f.apply_symm_apply j
  have hvc : v ≠ c := by
    intro e
    have hz : j = 0 := hv.symm.trans (e ▸ hc)
    have hval := congrArg Fin.val hz
    change d = 0 at hval
    omega
  exact ⟨c, v, (hstar v hvc).1, by rw [hc,hv]; simp [j]⟩


end GracefulTreesDag.UniversalStarTreeGracefulEliminator
