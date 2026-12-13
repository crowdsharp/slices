import W10MonotoneResolventStep5Dag.Specs
import Mathlib.Tactic.Linarith

open scoped Classical

namespace W10MonotoneResolventStep5Dag.InverseSquareScalingDivisionAdapter


theorem inv_sq_div_ok : W10MonotoneResolventStep5Dag.Specs.InverseSquareScalingDivisionAdapterSpec := by
  intro U S h
  linarith only [h]

end W10MonotoneResolventStep5Dag.InverseSquareScalingDivisionAdapter
