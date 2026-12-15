import CaccettaHaggkvistDag.Specs

open scoped Classical

namespace CaccettaHaggkvistDag.SparseOutdegreeTwoPlusCaccettaGate


theorem sparse_outdeg_two_plus_caccetta_gate_ok : CaccettaHaggkvistDag.Specs.SparseOutdegreeTwoPlusCaccettaGateSpec := by
  intro hOne hDense _ htail n d arc hn hd hloop hdeg
  change Specs.HasShortDirCycle n d arc
  by_cases hD : d = 1
  · subst d
    exact hOne n arc hn hloop hdeg
  by_cases h : n ≤ 2 * d
  · exact hDense n d arc hn hd h hloop hdeg
  · exact htail n d arc (by omega) (by omega) hloop hdeg

end CaccettaHaggkvistDag.SparseOutdegreeTwoPlusCaccettaGate
