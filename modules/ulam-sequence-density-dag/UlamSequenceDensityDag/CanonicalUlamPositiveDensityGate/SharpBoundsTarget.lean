import UlamSequenceDensityDag.Specs

namespace UlamSequenceDensityDag.CanonicalUlamPositiveDensityGate

open UlamSequenceDensityDag.Specs

theorem canonical_ulam_density_gate_ok : CanonicalUlamPositiveDensityGateSpec := by
  intro unique ⟨u₀, δ, hu₀, hδ, hlimit⟩ u hu
  have he : u = u₀ := funext (unique u u₀ hu hu₀)
  subst u
  exact ⟨δ, hδ, hlimit⟩

#print axioms canonical_ulam_density_gate_ok

end UlamSequenceDensityDag.CanonicalUlamPositiveDensityGate
