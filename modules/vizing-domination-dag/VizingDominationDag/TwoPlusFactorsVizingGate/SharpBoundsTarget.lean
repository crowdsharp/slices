import VizingDominationDag.Specs

namespace VizingDominationDag.TwoPlusFactorsVizingGate

theorem two_plus_vizing_gate_ok : Specs.TwoPlusFactorsVizingGateSpec := by
  intro hunit _ _ htail m n G H kG kH D hG₀ hGₛ hH₀ hHₛ hG hH hD
  by_cases hsmall : kG ≤ 1 ∨ kH ≤ 1
  · exact hunit m n G H kG kH D hsmall hG hH hD
  · exact htail m n G H kG kH D (by omega) (by omega) hG₀ hGₛ hH₀ hHₛ hG hH hD

end VizingDominationDag.TwoPlusFactorsVizingGate
