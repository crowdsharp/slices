import ErdosHajnalInducedDag.Specs

open scoped Classical

namespace ErdosHajnalInducedDag.FourPlusVerticesErdosHajnalGate


theorem m_ge4_erdos_hajnal_gate_ok : ErdosHajnalInducedDag.Specs.FourPlusVerticesErdosHajnalGateSpec := by
  intro hsmall _ _ hlarge m adjH hm hirr hsym
  by_cases h : m ≤ 3
  · exact hsmall m adjH hm h hirr hsym
  · exact hlarge m adjH (by omega) hirr hsym

end ErdosHajnalInducedDag.FourPlusVerticesErdosHajnalGate
