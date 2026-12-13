import W10MonotoneResolventStep4Dag.Specs
import Mathlib.Tactic.Linarith

open scoped Classical

namespace W10MonotoneResolventStep4Dag.InverseSquareScalingDivisionAdapter


theorem inv_sq_div_ok : W10MonotoneResolventStep4Dag.Specs.InverseSquareScalingDivisionAdapterSpec := by
  intro U S h
  linarith only [h]

end W10MonotoneResolventStep4Dag.InverseSquareScalingDivisionAdapter
