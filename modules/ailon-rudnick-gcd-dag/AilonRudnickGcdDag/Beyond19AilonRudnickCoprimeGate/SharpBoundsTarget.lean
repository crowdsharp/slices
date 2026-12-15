import AilonRudnickGcdDag.Specs

open scoped Classical

namespace AilonRudnickGcdDag.Beyond19AilonRudnickCoprimeGate


theorem beyond19_ailon_rudnick_gate_ok : AilonRudnickGcdDag.Specs.Beyond19AilonRudnickCoprimeGateSpec := by
  intro hsmall hlarge N
  by_cases h19 : N ≤ 19
  · exact ⟨19, h19, by decide, hsmall.2.2.2.2.2.2.2⟩
  · exact hlarge N (by omega)

end AilonRudnickGcdDag.Beyond19AilonRudnickCoprimeGate
