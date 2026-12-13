import CasasAlveroDag.Specs

namespace CasasAlveroDag.DegreeThreePlusCasasAlveroGate

theorem deg3_plus_casas_alvero_gate_ok : Specs.DegreeThreePlusCasasAlveroGateSpec := by
  intro linear quadratic large n P hn hdeg hroots
  by_cases h₁ : n = 1
  · simpa only [h₁] using linear P (hdeg.trans h₁)
  by_cases h₂ : n = 2
  · have hroot := hroots 1 le_rfl (by omega)
    simpa only [h₂] using quadratic P (hdeg.trans h₂) (by simpa using hroot)
  exact large n P (by omega) hdeg hroots

#print axioms deg3_plus_casas_alvero_gate_ok
end CasasAlveroDag.DegreeThreePlusCasasAlveroGate
