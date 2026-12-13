import ErdosNesetrilStrongDag.Specs

open scoped Classical

namespace ErdosNesetrilStrongDag.DeltaFourPlusErdosNesetrilGate


theorem delta4_erdos_nesetril_gate_ok : ErdosNesetrilStrongDag.Specs.DeltaFourPlusErdosNesetrilGateSpec := by
  intro small three _ large n Δ adj hΔ hloop hsym hdeg
  by_cases hlow : Δ ≤ 2
  · exact small n Δ adj hΔ hlow hloop hsym hdeg
  · by_cases h : Δ = 3
    · subst Δ
      exact three n adj hloop hsym hdeg
    · exact large n Δ adj (by omega) hloop hsym hdeg

end ErdosNesetrilStrongDag.DeltaFourPlusErdosNesetrilGate
