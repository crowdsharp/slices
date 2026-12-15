import CaccettaHaggkvistDag.Specs

open scoped Classical

namespace CaccettaHaggkvistDag.SmallDigraphsUpToFourEliminator


theorem small_digraphs_four_caccetta_ok : CaccettaHaggkvistDag.Specs.SmallDigraphsUpToFourEliminatorSpec := by
  intro hOne hDense n d arc hn hn₄ hd hloop hdeg
  by_cases h : d = 1
  · subst d
    exact hOne n arc hn hloop hdeg
  exact hDense n d arc hn hd (by omega) hloop hdeg

end CaccettaHaggkvistDag.SmallDigraphsUpToFourEliminator
