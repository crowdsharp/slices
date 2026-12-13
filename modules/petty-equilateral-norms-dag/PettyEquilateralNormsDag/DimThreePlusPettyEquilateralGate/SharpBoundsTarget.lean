import PettyEquilateralNormsDag.Specs

namespace PettyEquilateralNormsDag.DimThreePlusPettyEquilateralGate

theorem d3_plus_petty_gate_ok : Specs.DimThreePlusPettyEquilateralGateSpec := by
  intro one two rest d normF hd hzero hscale htri hcont
  by_cases h₁ : d = 1
  · subst d
    exact one normF hzero hscale
  · by_cases h₂ : d = 2
    · subst d
      exact two normF hzero hscale htri hcont
    · exact rest d normF (by omega) hzero hscale htri hcont

#print axioms d3_plus_petty_gate_ok
end PettyEquilateralNormsDag.DimThreePlusPettyEquilateralGate
