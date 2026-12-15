import W11RennieCauchy1x11Dag.Specs
import Mathlib.Tactic.Linarith

open scoped Classical

namespace W11RennieCauchy1x11Dag.PointwiseRennieSecantUpperWitness


theorem rennie_secant_ok : W11RennieCauchy1x11Dag.Specs.PointwiseRennieSecantUpperWitnessSpec := by
  intro x hlo hhi
  have hx : 0 < x := by linarith only [hlo]
  have hprod := mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)
  apply le_of_mul_le_mul_right _ hx
  rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hx)]
  nlinarith only [hprod]

end W11RennieCauchy1x11Dag.PointwiseRennieSecantUpperWitness
