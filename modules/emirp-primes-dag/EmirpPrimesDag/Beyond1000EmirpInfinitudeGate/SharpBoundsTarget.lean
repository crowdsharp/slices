import EmirpPrimesDag.Specs

open scoped Classical

namespace EmirpPrimesDag.Beyond1000EmirpInfinitudeGate


theorem beyond1000_emirp_gate_ok : EmirpPrimesDag.Specs.Beyond1000EmirpInfinitudeGateSpec := by
  intro _ hsmall _ hlarge N
  by_cases h : N ≤ 1000
  · obtain ⟨p, hp, _, hprime, hdiff, hrev⟩ := hsmall.2 N h
    exact ⟨p, hp, hprime, hdiff, hrev⟩
  · exact hlarge N (by omega)

end EmirpPrimesDag.Beyond1000EmirpInfinitudeGate
