import RyserHypergraphDag.Specs

open scoped Classical

namespace RyserHypergraphDag.ThreePlusPartiteRyserGate


theorem three_plus_partite_ryser_gate_ok : RyserHypergraphDag.Specs.ThreePlusPartiteRyserGateSpec := by
  intro positive _ bipartite tail r m E edge ν hr hE hmatch
  by_cases h : r = 2
  · subst r
    exact bipartite m E edge ν hE hmatch
  · exact tail r m E edge ν (by omega) hE (positive r m E edge ν hE hmatch) hmatch

end RyserHypergraphDag.ThreePlusPartiteRyserGate
