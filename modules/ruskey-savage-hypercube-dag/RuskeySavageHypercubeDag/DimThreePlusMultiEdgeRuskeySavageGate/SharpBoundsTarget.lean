import RuskeySavageHypercubeDag.Specs

open scoped Classical

namespace RuskeySavageHypercubeDag.DimThreePlusMultiEdgeRuskeySavageGate


theorem d3_multiedge_ruskey_savage_gate_ok : RuskeySavageHypercubeDag.Specs.DimThreePlusMultiEdgeRuskeySavageGateSpec := by
  intro hone htwo hmany d hd M hM hmatch
  by_cases hsize : M.card ≤ 1
  · exact hone d hd M hsize hM
  · by_cases he : d = 2
    · subst d
      exact htwo M hM hmatch
    · exact hmany d (by omega) M (by omega) hM hmatch

end RuskeySavageHypercubeDag.DimThreePlusMultiEdgeRuskeySavageGate
