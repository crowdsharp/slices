import DedekindArtinHolomorphyDag.Specs

namespace DedekindArtinHolomorphyDag.DegreeThreePlusDedekindArtinGate

theorem deg3_plus_dedekind_gate_ok : Specs.DegreeThreePlusDedekindArtinGateSpec := by
  intro h₁ h₂ h₃ K _ _
  have hr : 0 < Module.finrank ℚ K := Module.finrank_pos
  by_cases he₁ : Module.finrank ℚ K = 1
  · exact h₁ K he₁
  by_cases he₂ : Module.finrank ℚ K = 2
  · exact h₂ K he₂
  exact h₃ K (by omega)

end DedekindArtinHolomorphyDag.DegreeThreePlusDedekindArtinGate
