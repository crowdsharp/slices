import W12ZModEnergyN8Dag.Specs
import Mathlib.Tactic.Linarith

open scoped Classical

namespace W12ZModEnergyN8Dag.MonotoneQuadraticEnergyFloorAdapter


theorem zmod_quad_mono_ok : W12ZModEnergyN8Dag.Specs.MonotoneQuadraticEnergyFloorAdapterSpec := by
  intro r hr
  nlinarith only [hr, sq_nonneg (r - (2 : ℝ) / 7)]

end W12ZModEnergyN8Dag.MonotoneQuadraticEnergyFloorAdapter
