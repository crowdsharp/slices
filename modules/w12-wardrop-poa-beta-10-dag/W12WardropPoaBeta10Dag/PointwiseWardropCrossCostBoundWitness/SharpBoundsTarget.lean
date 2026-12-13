import W12WardropPoaBeta10Dag.Specs
import Mathlib.Tactic.Linarith

open scoped Classical

namespace W12WardropPoaBeta10Dag.PointwiseWardropCrossCostBoundWitness


theorem wardrop_cross_cost_ok : W12WardropPoaBeta10Dag.Specs.PointwiseWardropCrossCostBoundWitnessSpec := by
  intro a b x y _ hb hx _ hcal
  have hsq := mul_nonneg hb (sq_nonneg (y - x / 2))
  have hslack := mul_nonneg hx (sub_nonneg.mpr hcal)
  nlinarith only [hsq, hslack]

end W12WardropPoaBeta10Dag.PointwiseWardropCrossCostBoundWitness
