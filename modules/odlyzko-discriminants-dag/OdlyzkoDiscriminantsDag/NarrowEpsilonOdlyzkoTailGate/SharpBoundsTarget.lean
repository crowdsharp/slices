import OdlyzkoDiscriminantsDag.Specs

open scoped Classical

namespace OdlyzkoDiscriminantsDag.NarrowEpsilonOdlyzkoTailGate


theorem narrow_eps_odlyzko_gate_ok : OdlyzkoDiscriminantsDag.Specs.NarrowEpsilonOdlyzkoTailGateSpec := by
  intro hfloor hlarge _ hnarrow ε hε
  by_cases hb : ε < 8 * Real.pi * Real.exp Real.eulerMascheroniConstant - 1
  · obtain ⟨N, _, hN⟩ := hnarrow ε hε hb
    exact ⟨N,hN⟩
  · refine ⟨1,?_⟩
    intro K _ _ _
    exact hlarge hfloor ε (le_of_not_gt hb) K

end OdlyzkoDiscriminantsDag.NarrowEpsilonOdlyzkoTailGate
