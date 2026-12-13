import SumnerTournamentTreesDag.Specs

open scoped Classical

namespace SumnerTournamentTreesDag.FivePlusVerticesSumnerTournamentGate


theorem n5_plus_sumner_gate_ok : SumnerTournamentTreesDag.Specs.FivePlusVerticesSumnerTournamentGateSpec := by
  intro _ _ hsmall hlarge n hn
  by_cases h : n ≤ 4
  · exact hsmall n hn h
  · exact hlarge n (by omega)

end SumnerTournamentTreesDag.FivePlusVerticesSumnerTournamentGate
