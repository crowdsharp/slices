import EulerPentagonalDag.Specs
import Mathlib.Tactic.Linarith
namespace EulerPentagonalDag.NonzeroDoubleFloorWitness
open EulerPentagonalDag.Specs
theorem nonzero_double_floor_ok : NonzeroDoubleFloorWitnessSpec := by
  intro m hm
  have product : 0 ≤ (m - 1) * (3 * m + 2) := by
    by_cases h : 1 ≤ m
    · exact mul_nonneg (by omega) (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  nlinarith only [product]
#print axioms nonzero_double_floor_ok
end EulerPentagonalDag.NonzeroDoubleFloorWitness
