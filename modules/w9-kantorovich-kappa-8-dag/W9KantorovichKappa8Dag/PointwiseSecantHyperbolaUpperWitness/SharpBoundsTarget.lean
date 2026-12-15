import W9KantorovichKappa8Dag.Specs
import Mathlib.Tactic.Linarith

namespace W9KantorovichKappa8Dag.PointwiseSecantHyperbolaUpperWitness

theorem secant_hyp_upper_ok : Specs.PointwiseSecantHyperbolaUpperWitnessSpec := by
  intro x hlo hhi
  have hx : 0 < x := zero_lt_one.trans_le hlo
  have hfrac : (8 : ℝ) / x ≤ 9 - x := by
    apply (div_le_iff₀ hx).mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)]
  linarith only [hfrac]

#print axioms secant_hyp_upper_ok
end W9KantorovichKappa8Dag.PointwiseSecantHyperbolaUpperWitness
