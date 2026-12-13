import Erdos688CoveringDag.Specs

open scoped Classical

namespace Erdos688CoveringDag.SmallExponentShiftedPrimeCoveringGate


theorem small_exp_erdos688_gate_ok : Erdos688CoveringDag.Specs.SmallExponentShiftedPrimeCoveringGateSpec := by
  intro _ _ _ hsmall hlarge ε hε
  obtain ⟨ε₀, _, he⟩ := hsmall
  by_cases h : ε ≤ ε₀
  · exact he ε hε h
  · exact hlarge ε hε

end Erdos688CoveringDag.SmallExponentShiftedPrimeCoveringGate
