import SumsThreeCubesDag.Specs

namespace SumsThreeCubesDag.PositiveLinearDensityThreeCubesGate

theorem pos_density_3cubes_gate_ok : Specs.PositiveLinearDensityThreeCubesGateSpec := by
  intro _ _ _ hd
  obtain ⟨c, N, hc, _, hN⟩ := hd
  exact ⟨c,hc,N,hN⟩

#print axioms pos_density_3cubes_gate_ok
end SumsThreeCubesDag.PositiveLinearDensityThreeCubesGate
