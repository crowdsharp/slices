import SiegelRegularPrimesDag.Specs

open scoped Classical

namespace SiegelRegularPrimesDag.Beyond13KummerRegularSiegelGate


theorem beyond13_siegel_regular_gate_ok : SiegelRegularPrimesDag.Specs.Beyond13KummerRegularSiegelGateSpec := by
  intro hsmall hlarge N
  by_cases h : N ≤ 13
  · exact ⟨13, h, hsmall.2.2⟩
  · exact hlarge N (by omega)

end SiegelRegularPrimesDag.Beyond13KummerRegularSiegelGate
