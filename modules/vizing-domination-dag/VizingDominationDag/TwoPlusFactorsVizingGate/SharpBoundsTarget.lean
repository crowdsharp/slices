import VizingDominationDag.Specs

namespace VizingDominationDag.TwoPlusFactorsVizingGate

open Specs

theorem two_plus_vizing_gate_ok : TwoPlusFactorsVizingGateSpec := by
  intro hone _ _ hlarge m n adjG adjH kG kH D hg₀ hg hv₀ hv hG hH hD
  by_cases h : kG ≤ 1 ∨ kH ≤ 1
  · exact hone m n adjG adjH kG kH D h hG hH hD
  · exact hlarge m n adjG adjH kG kH D (by omega) (by omega) hg₀ hg hv₀ hv hG hH hD

#print axioms two_plus_vizing_gate_ok

end VizingDominationDag.TwoPlusFactorsVizingGate
