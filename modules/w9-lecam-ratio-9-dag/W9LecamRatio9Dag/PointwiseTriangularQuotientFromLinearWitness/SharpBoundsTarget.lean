import W9LecamRatio9Dag.Specs
import Mathlib.Tactic.Linarith

namespace W9LecamRatio9Dag.PointwiseTriangularQuotientFromLinearWitness

theorem tri_quotient_bound_ok : Specs.PointwiseTriangularQuotientFromLinearWitnessSpec := by
  intro p q hp hq h
  have scaled : |p - q| ≤ (4 / 5 : ℝ) * (p + q) := by linarith only [h]
  apply (div_le_iff₀ (add_pos hp hq)).mpr
  rw [← sq_abs]
  nlinarith only [mul_le_mul_of_nonneg_right scaled (abs_nonneg (p - q))]

#print axioms tri_quotient_bound_ok
end W9LecamRatio9Dag.PointwiseTriangularQuotientFromLinearWitness
