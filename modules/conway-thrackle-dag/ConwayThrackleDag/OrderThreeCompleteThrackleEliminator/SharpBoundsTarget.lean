import ConwayThrackleDag.Specs
import Mathlib.Data.Fintype.Card

open scoped Classical
open ConwayThrackleDag.Specs

namespace ConwayThrackleDag.OrderThreeCompleteThrackleEliminator


theorem n3_conway_thrackle_ok : ConwayThrackleDag.Specs.OrderThreeCompleteThrackleEliminatorSpec := by
  intro m u v hu hv
  let code (e : Fin m) : Fin 3 :=
    ⟨(u e).val + (v e).val - 1, by
      have ht : (u e).val < (v e).val := hu e
      have hb := (v e).isLt
      omega⟩
  have hc : Function.Injective code := by
    intro e f hef
    by_contra hn
    apply hv e f hn
    have hs := congrArg Fin.val hef
    change (u e).val + (v e).val - 1 = (u f).val + (v f).val - 1 at hs
    have he : (u e).val < (v e).val := hu e
    have hf : (u f).val < (v f).val := hu f
    have hb₁ := (v e).isLt
    have hb₂ := (v f).isLt
    have hleft : (u e).val = (u f).val := by omega
    have hright : (v e).val = (v f).val := by omega
    exact Prod.ext (Fin.ext hleft) (Fin.ext hright)
  simpa using Fintype.card_le_of_injective code hc

end ConwayThrackleDag.OrderThreeCompleteThrackleEliminator
