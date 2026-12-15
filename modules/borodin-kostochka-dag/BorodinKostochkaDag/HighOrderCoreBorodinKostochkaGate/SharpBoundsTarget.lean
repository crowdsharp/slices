import BorodinKostochkaDag.Specs

open scoped Classical

namespace BorodinKostochkaDag.HighOrderCoreBorodinKostochkaGate


theorem d_plus2_core_bk_gate_ok : BorodinKostochkaDag.Specs.HighOrderCoreBorodinKostochkaGateSpec := by
  intro hsmall _ htail n D G hD hmax hclique
  obtain ⟨hn, he⟩ := hsmall G hD hmax hclique
  by_cases h : n = D + 1
  · exact he h
  · exact htail G hD (by omega) hmax hclique

end BorodinKostochkaDag.HighOrderCoreBorodinKostochkaGate
