import W8LegendreSqDag.Specs

open scoped Classical

namespace W8LegendreSqDag.Beyond100LegendreSquareGate


theorem beyond100_legendre_sq_gate_ok : W8LegendreSqDag.Specs.Beyond100LegendreSquareGateSpec := by
  intro h₁ h₂ h₃ htail n hn
  by_cases h30 : n ≤ 30
  · exact h₁ n hn h30
  by_cases h60 : n ≤ 60
  · exact h₂ n (by omega) h60
  by_cases h100 : n ≤ 100
  · exact h₃ n (by omega) h100
  exact htail n (by omega)

end W8LegendreSqDag.Beyond100LegendreSquareGate
