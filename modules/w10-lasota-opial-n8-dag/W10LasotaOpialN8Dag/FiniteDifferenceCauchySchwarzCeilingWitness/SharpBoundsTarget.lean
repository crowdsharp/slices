import W10LasotaOpialN8Dag.Specs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace W10LasotaOpialN8Dag.FiniteDifferenceCauchySchwarzCeilingWitness

theorem diff_cs_ceil_ok : Specs.FiniteDifferenceCauchySchwarzCeilingWitnessSpec := by
  intro x
  simpa [sq_abs, nsmul_eq_mul] using
    Finset.sum_mul_sq_le_sq_mul_sq (Finset.range 8)
      (fun _ => (1 : ℝ)) (fun j => |x (j + 1) - x j|)

#print axioms diff_cs_ceil_ok
end W10LasotaOpialN8Dag.FiniteDifferenceCauchySchwarzCeilingWitness
