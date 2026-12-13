import ThomassenCycleChordDag.Specs
import Mathlib.Data.Fintype.Card

open scoped Classical

namespace ThomassenCycleChordDag.NonHamiltonianLongestCycleThomassenGate


theorem nonham_thomassen_chord_gate_ok : ThomassenCycleChordDag.Specs.NonHamiltonianLongestCycleThomassenGateSpec := by
  intro hdeg hham htri htail n G hn hconn L hL c hc hmax
  by_cases hthree : L = 3
  · subst L
    obtain ⟨L', c', hL', hc'⟩ := htri G hn hconn c hc
    exact (hmax L' hL' c' hc').elim
  have hLn : L ≤ n := by simpa using Fintype.card_le_of_injective c c.injective
  rcases lt_or_eq_of_le hLn with hlt | heq
  · exact htail G (by omega) hconn L (by omega) hlt c hc hmax
  · subst L
    exact hham hdeg G hn hconn c hc

end ThomassenCycleChordDag.NonHamiltonianLongestCycleThomassenGate
