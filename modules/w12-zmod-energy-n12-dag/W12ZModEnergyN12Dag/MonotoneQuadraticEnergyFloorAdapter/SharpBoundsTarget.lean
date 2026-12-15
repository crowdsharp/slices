import W12ZModEnergyN12Dag.Specs
import Mathlib.Tactic.Linarith

open scoped Classical

namespace W12ZModEnergyN12Dag.MonotoneQuadraticEnergyFloorAdapter


theorem zmod_quad_mono_ok : W12ZModEnergyN12Dag.Specs.MonotoneQuadraticEnergyFloorAdapterSpec := by
  intro r hr
  nlinarith only [hr, sq_nonneg (r - (3 : ℝ) / 11)]

end W12ZModEnergyN12Dag.MonotoneQuadraticEnergyFloorAdapter
