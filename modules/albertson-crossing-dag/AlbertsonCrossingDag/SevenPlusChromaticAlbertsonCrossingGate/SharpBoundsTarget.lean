import AlbertsonCrossingDag.Specs

open scoped Classical

namespace AlbertsonCrossingDag.SevenPlusChromaticAlbertsonCrossingGate


theorem r7_plus_albertson_gate_ok : AlbertsonCrossingDag.Specs.SevenPlusChromaticAlbertsonCrossingGateSpec := by
  intro hfive _ hsix htail n r adj pts hr hrn hdiag hsym hcolor hgeneral
  change _ ≤ AlbertsonCrossingDag.Specs.straightLineCrossings n adj pts
  have casesR : r = 5 ∨ r = 6 ∨ 7 ≤ r := by omega
  rcases casesR with rfl | rfl | h
  · exact hfive n adj pts hrn hdiag hsym hcolor hgeneral
  · exact hsix n adj pts hrn hdiag hsym hcolor hgeneral
  · exact htail n r adj pts h hrn hdiag hsym hcolor hgeneral

end AlbertsonCrossingDag.SevenPlusChromaticAlbertsonCrossingGate
