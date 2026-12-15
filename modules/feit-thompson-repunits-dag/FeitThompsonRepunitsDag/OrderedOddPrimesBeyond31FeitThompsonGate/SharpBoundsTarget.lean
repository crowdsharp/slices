import FeitThompsonRepunitsDag.Specs

open scoped Classical

namespace FeitThompsonRepunitsDag.OrderedOddPrimesBeyond31FeitThompsonGate


theorem ordered_odd_beyond_31_ft_gate_ok : FeitThompsonRepunitsDag.Specs.OrderedOddPrimesBeyond31FeitThompsonGateSpec := by
  intro htwo hgt hsmall htail p q hp hq hne
  by_cases h : p = 2 ∨ q = 2
  · exact htwo p q hp hq hne h
  have hp₃ : 3 ≤ p := by
    have := hp.two_le
    omega
  have hq₃ : 3 ≤ q := by
    have := hq.two_le
    omega
  by_cases hqp : q < p
  · exact (hgt p q hq₃ hqp).2.2
  by_cases h31 : q ≤ 31
  · exact hsmall p q hp hq hp₃ (by omega) h31
  · exact htail p q hp hq hp₃ (by omega) (by omega)

end FeitThompsonRepunitsDag.OrderedOddPrimesBeyond31FeitThompsonGate
