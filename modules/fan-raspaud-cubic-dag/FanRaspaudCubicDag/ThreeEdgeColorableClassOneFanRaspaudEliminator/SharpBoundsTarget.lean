import FanRaspaudCubicDag.Specs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Basic

namespace FanRaspaudCubicDag.ThreeEdgeColorableClassOneFanRaspaudEliminator

open Specs

theorem class1_tait_fan_raspaud_ok : ThreeEdgeColorableClassOneFanRaspaudEliminatorSpec := by
  intro n adj _ ⟨_, hsym, hdegree, _⟩ ⟨color, hcsym, hproper⟩
  let neighbors (u : Fin (2 * n)) := Finset.univ.filter (fun v => adj u v = true)
  have uniqueColor (u v w : Fin (2 * n)) (hv : adj u v = true) (hw : adj u w = true)
      (h : color u v = color u w) : v = w := by
    by_contra hne
    exact hproper u v w hv hw hne h
  have existsColor (u : Fin (2 * n)) (i : Fin 3) :
      ∃ v, adj u v = true ∧ color u v = i := by
    let fc : neighbors u → Fin 3 := fun v => color u v
    have adjOfMem (v : neighbors u) : adj u v = true :=
      (Finset.mem_filter.mp v.property).2
    have hinj : Function.Injective fc := by
      intro v w h
      exact Subtype.ext (uniqueColor u v w (adjOfMem v) (adjOfMem w) h)
    have hcard : Fintype.card (neighbors u) = Fintype.card (Fin 3) := by
      rw [Fintype.card_coe, Fintype.card_fin]
      exact hdegree u
    obtain ⟨v, hv⟩ := ((Fintype.bijective_iff_injective_and_card fc).mpr ⟨hinj, hcard⟩).2 i
    exact ⟨v, adjOfMem v, hv⟩
  choose mate hAdj hCol using existsColor
  have invol (i : Fin 3) : Function.Involutive (fun u => mate u i) := by
    intro u
    have hedge : adj (mate u i) u = true := (hsym (mate u i) u).trans (hAdj u i)
    have hcol : color (mate u i) u = i := (hcsym _ _ hedge).trans (hCol u i)
    exact uniqueColor (mate u i) (mate (mate u i) i) u (hAdj (mate u i) i)
      hedge ((hCol (mate u i) i).trans hcol.symm)
  let σ (i : Fin 3) : Equiv.Perm (Fin (2 * n)) := Function.Involutive.toPerm _ (invol i)
  have perfect (i : Fin 3) : IsOneFactor adj (σ i) := fun u => ⟨invol i u, hAdj u i⟩
  refine ⟨σ 0, σ 1, σ 2, perfect 0, perfect 1, perfect 2, ?_⟩
  intro u ⟨h, _⟩
  have hmate : mate u 0 = mate u 1 := h
  have hbad : (0 : Fin 3) = 1 := (hCol u 0).symm.trans
    ((congrArg (color u) hmate).trans (hCol u 1))
  exact (by decide : (0 : Fin 3) ≠ 1) hbad

#print axioms class1_tait_fan_raspaud_ok

end FanRaspaudCubicDag.ThreeEdgeColorableClassOneFanRaspaudEliminator
