import EulerPentagonalDag.Specs
import Mathlib.Tactic.Ring
namespace EulerPentagonalDag.DifferenceFactorizationWitness
open EulerPentagonalDag.Specs
theorem difference_factorization_ok : DifferenceFactorizationWitnessSpec := by
  constructor
  · intro m n
    ring
  · intro k
    omega
#print axioms difference_factorization_ok
end EulerPentagonalDag.DifferenceFactorizationWitness
