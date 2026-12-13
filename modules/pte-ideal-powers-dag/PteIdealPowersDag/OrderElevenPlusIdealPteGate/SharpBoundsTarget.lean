import PteIdealPowersDag.Specs

open scoped Classical

namespace PteIdealPowersDag.OrderElevenPlusIdealPteGate


theorem order11_plus_pte_gate_ok : PteIdealPowersDag.Specs.OrderElevenPlusIdealPteGateSpec := by
  intro hsmall hmid _ hlarge n hn
  by_cases h4 : n ≤ 4
  · exact hsmall n hn h4
  · by_cases h10 : n ≤ 10
    · exact hmid n (by omega) h10
    · exact hlarge n (by omega)

end PteIdealPowersDag.OrderElevenPlusIdealPteGate
