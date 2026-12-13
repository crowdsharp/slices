import SidorenkoDensityDag.Specs

open scoped Classical

namespace SidorenkoDensityDag.FourPlusVerticesNonStarSidorenkoGate


theorem v4_plus_sidorenko_gate_ok : SidorenkoDensityDag.Specs.FourPlusVerticesNonStarSidorenkoGateSpec := by
  intro hone hsmall hlarge v n hn H A hb hsymm
  by_cases hv : v ≤ 3
  · exact hsmall hn H A hv hb hsymm
  · let e := (Finset.univ.filter (fun p : Fin v × Fin v => p.1.val < p.2.val ∧ H.Adj p.1 p.2)).card
    by_cases he : e ≤ 1
    · exact hone hn H A hb hsymm he
    · exact hlarge hn H A (by omega) hb hsymm (show 2 ≤ e by omega)

end SidorenkoDensityDag.FourPlusVerticesNonStarSidorenkoGate
