import DedekindArtinHolomorphyDag.Specs

namespace DedekindArtinHolomorphyDag.DegreeThreePlusDedekindArtinGate

open Specs

theorem deg3_plus_dedekind_gate_ok : DegreeThreePlusDedekindArtinGateSpec := by
  intro hone htwo hlarge K _ _ _
  have hp : 0 < Module.finrank ℚ K := Module.finrank_pos
  by_cases h₁ : Module.finrank ℚ K = 1
  · exact hone K h₁
  · by_cases h₂ : Module.finrank ℚ K = 2
    · exact htwo K h₂
    · exact hlarge K (by omega)

#print axioms deg3_plus_dedekind_gate_ok

end DedekindArtinHolomorphyDag.DegreeThreePlusDedekindArtinGate
