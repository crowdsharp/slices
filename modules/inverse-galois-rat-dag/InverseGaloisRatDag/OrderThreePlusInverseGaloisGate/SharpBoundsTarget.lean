import InverseGaloisRatDag.Specs

open scoped Classical

namespace InverseGaloisRatDag.OrderThreePlusInverseGaloisGate


theorem card3_plus_inv_galois_gate_ok : InverseGaloisRatDag.Specs.OrderThreePlusInverseGaloisGateSpec := by
  intro hone htwo hlarge G _ _
  have hpos : 0 < Fintype.card G := Fintype.card_pos
  by_cases h₁ : Fintype.card G = 1
  · exact hone G h₁
  · by_cases h₂ : Fintype.card G = 2
    · exact htwo G h₂
    · exact hlarge G (by omega)

end InverseGaloisRatDag.OrderThreePlusInverseGaloisGate
