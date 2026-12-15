import EulerPentagonalDag.Specs
import EulerPentagonalDag.EvenNumeratorExactDivAdapter
import EulerPentagonalDag.NonzeroDoubleFloorWitness
import EulerPentagonalDag.DifferenceFactorizationWitness
import EulerPentagonalDag.ReductionGate

open scoped Classical

namespace SharpBounds

def genPent (m : ℤ) : ℤ := m * (3 * m - 1) / 2

def target_conjecture : Prop :=
  (∀ m : ℤ, m ≠ 0 → 1 ≤ genPent m) ∧
  (∀ m n : ℤ, genPent m = genPent n → m = n)

theorem target_theorem : target_conjecture :=
  EulerPentagonalDag.ReductionGate.reduction_gate_ok
    EulerPentagonalDag.EvenNumeratorExactDivAdapter.even_numerator_exact_div_ok
    EulerPentagonalDag.NonzeroDoubleFloorWitness.nonzero_double_floor_ok
    EulerPentagonalDag.DifferenceFactorizationWitness.difference_factorization_ok

#print axioms target_theorem

end SharpBounds
