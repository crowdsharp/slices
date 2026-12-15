import W11RennieCauchy1x7Dag.Specs
import Mathlib.Tactic.Linarith

namespace W11RennieCauchy1x7Dag.PointwiseRennieSecantUpperWitness

theorem rennie_secant_ok : W11RennieCauchy1x7Dag.Specs.PointwiseRennieSecantUpperWitnessSpec := by
  intro x hlo hhi
  have hx : 0 < x := lt_of_lt_of_le zero_lt_one hlo
  have hprod : 0 ≤ (x - 1) * (7 - x) :=
    mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)
  have hdiv : (7 : ℝ) / x ≤ 8 - x :=
    (div_le_iff₀ hx).2 (by nlinarith only [hprod])
  linarith only [hdiv]

#print axioms rennie_secant_ok

end W11RennieCauchy1x7Dag.PointwiseRennieSecantUpperWitness
