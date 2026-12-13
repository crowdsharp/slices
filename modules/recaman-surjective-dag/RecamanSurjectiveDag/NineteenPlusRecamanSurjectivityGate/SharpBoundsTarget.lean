import RecamanSurjectiveDag.Specs

open scoped Classical

namespace RecamanSurjectiveDag.NineteenPlusRecamanSurjectivityGate


theorem nineteen_plus_recaman_gate_ok : RecamanSurjectiveDag.Specs.NineteenPlusRecamanSurjectivityGateSpec := by
  intro _ hsmall _ hlarge m
  by_cases hm : m ≤ 18
  · obtain ⟨n, _, hn⟩ := hsmall m hm
    exact ⟨n, hn⟩
  · exact hlarge m (by omega)

end RecamanSurjectiveDag.NineteenPlusRecamanSurjectivityGate
