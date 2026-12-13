import W10LasotaOpialN3Dag.Specs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open scoped Classical

namespace W10LasotaOpialN3Dag.FiniteDifferenceCauchySchwarzCeilingWitness


theorem diff_cs_ceil_ok : W10LasotaOpialN3Dag.Specs.FiniteDifferenceCauchySchwarzCeilingWitnessSpec := by
  intro x
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range 3)
    (fun j => |x (j + 1) - x j|) (fun _ => (1 : ℝ))
  simpa [sq_abs, nsmul_eq_mul, mul_comm] using h

end W10LasotaOpialN3Dag.FiniteDifferenceCauchySchwarzCeilingWitness
