import MersenneInfinitudeDag.Specs

open scoped Classical

namespace MersenneInfinitudeDag.FilteredMersennePrimeTailGate


theorem filtered_mersenne_tail_gate_ok : MersenneInfinitudeDag.Specs.FilteredMersennePrimeTailGateSpec := by
  intro _ _ hprefix htail N
  by_cases h : N ≤ 19
  · exact hprefix N h
  · obtain ⟨p,hp,hprime,_,hm⟩ := htail N (by omega)
    exact ⟨p,hp,hprime,hm⟩

end MersenneInfinitudeDag.FilteredMersennePrimeTailGate
