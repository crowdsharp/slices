import W9LecamRatio11Dag.Specs
import Mathlib.Tactic.Linarith

open scoped Classical

namespace W9LecamRatio11Dag.PointwiseTriangularQuotientFromLinearWitness


theorem tri_quotient_bound_ok : W9LecamRatio11Dag.Specs.PointwiseTriangularQuotientFromLinearWitnessSpec := by
  intro p q hp hq h
  apply (div_le_iff₀ (add_pos hp hq)).2
  have hh := mul_le_mul_of_nonneg_left h (abs_nonneg (p - q))
  rw [← sq_abs (p - q)]
  nlinarith only [hh]

end W9LecamRatio11Dag.PointwiseTriangularQuotientFromLinearWitness
