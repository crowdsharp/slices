import W12ZModEnergyN6Dag.Specs
import Mathlib.Tactic.Linarith

open scoped Classical

namespace W12ZModEnergyN6Dag.MonotoneQuadraticEnergyFloorAdapter


theorem zmod_quad_mono_ok : W12ZModEnergyN6Dag.Specs.MonotoneQuadraticEnergyFloorAdapterSpec := by
  intro r hr
  nlinarith only [hr, sq_nonneg (r - (3 : ℝ) / 10)]

end W12ZModEnergyN6Dag.MonotoneQuadraticEnergyFloorAdapter
