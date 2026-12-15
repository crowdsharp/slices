import ZaunerSicPovmDag.Specs

namespace ZaunerSicPovmDag.DimFourPlusZaunerSicGate

open Specs

theorem dim_four_plus_zauner_gate_ok : DimFourPlusZaunerSicGateSpec := by
  intro _ h₂ h₃ hlarge d hd
  by_cases h : 4 ≤ d
  · exact hlarge d h
  · have hs : d = 2 ∨ d = 3 := by omega
    rcases hs with rfl | rfl
    · exact h₂
    · exact h₃

#print axioms dim_four_plus_zauner_gate_ok

end ZaunerSicPovmDag.DimFourPlusZaunerSicGate
