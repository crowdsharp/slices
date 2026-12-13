import AlonBoppanaSpectralDag.Specs

open scoped Classical

namespace AlonBoppanaSpectralDag.ReductionGate


theorem reduction_gate_ok : AlonBoppanaSpectralDag.Specs.ReductionGateSpec := by
  intro cycle radial d ε hd hε
  by_cases h : d = 2
  · subst d
    exact cycle ε hε
  · exact radial d ε (by omega) hε

end AlonBoppanaSpectralDag.ReductionGate
