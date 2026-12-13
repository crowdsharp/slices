import W12ZModEnergyN3Dag.Specs
import Mathlib.Tactic.Linarith

open scoped Classical

namespace W12ZModEnergyN3Dag.MonotoneQuadraticEnergyFloorAdapter


theorem zmod_quad_mono_ok : W12ZModEnergyN3Dag.Specs.MonotoneQuadraticEnergyFloorAdapterSpec := by
  intro r hr
  nlinarith only [hr, sq_nonneg (r - (3 : ℝ) / 8)]

end W12ZModEnergyN3Dag.MonotoneQuadraticEnergyFloorAdapter
