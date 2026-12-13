import ChvatalSankoffLcsDag.Specs

open scoped Classical

namespace ChvatalSankoffLcsDag.LengthFourPlusChvatalSankoffGate


theorem n4_plus_chvatal_sankoff_gate_ok : ChvatalSankoffLcsDag.Specs.LengthFourPlusChvatalSankoffGateSpec := by
  intro small large n hn
  by_cases h : n ≤ 3
  · exact small n hn h
  · exact large n (by omega)

end ChvatalSankoffLcsDag.LengthFourPlusChvatalSankoffGate
