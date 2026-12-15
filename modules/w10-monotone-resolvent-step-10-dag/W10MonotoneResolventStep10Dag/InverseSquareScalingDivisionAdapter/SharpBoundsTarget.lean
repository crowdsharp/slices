import W10MonotoneResolventStep10Dag.Specs
import Mathlib.Tactic.Linarith

namespace W10MonotoneResolventStep10Dag.InverseSquareScalingDivisionAdapter

theorem inv_sq_div_ok : Specs.InverseSquareScalingDivisionAdapterSpec := by
  intro U S h
  linarith only [h]

#print axioms inv_sq_div_ok
end W10MonotoneResolventStep10Dag.InverseSquareScalingDivisionAdapter
