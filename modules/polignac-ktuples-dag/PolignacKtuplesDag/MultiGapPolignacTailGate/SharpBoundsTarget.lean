import PolignacKtuplesDag.Specs

open scoped Classical

namespace PolignacKtuplesDag.MultiGapPolignacTailGate


theorem multi_gap_polignac_gate_ok : PolignacKtuplesDag.Specs.MultiGapPolignacTailGateSpec := by
  intro _ _ hpre htail k N hk
  by_cases h : k ≤ 5 ∧ N ≤ 100
  · exact hpre k N hk h.1 h.2
  · exact htail k N hk (by omega)

end PolignacKtuplesDag.MultiGapPolignacTailGate
