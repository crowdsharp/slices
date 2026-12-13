import W12ZModEnergyN10Dag.Specs
import Mathlib.Tactic.Linarith

open scoped Classical

namespace W12ZModEnergyN10Dag.MonotoneQuadraticEnergyFloorAdapter


theorem zmod_quad_mono_ok : W12ZModEnergyN10Dag.Specs.MonotoneQuadraticEnergyFloorAdapterSpec := by
  intro r hr
  nlinarith only [hr, sq_nonneg (r - (5 : ℝ) / 18)]

end W12ZModEnergyN10Dag.MonotoneQuadraticEnergyFloorAdapter
