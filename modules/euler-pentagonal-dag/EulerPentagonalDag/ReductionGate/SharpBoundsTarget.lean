import EulerPentagonalDag.Specs
namespace EulerPentagonalDag.ReductionGate
open EulerPentagonalDag.Specs
theorem reduction_gate_ok : ReductionGateSpec := by
  intro exactDivision floor factorization
  constructor
  · intro m hm
    have h := floor m hm
    rw [← exactDivision m] at h
    omega
  · intro m n h
    have hmn := factorization.1 m n
    rw [← exactDivision m, ← exactDivision n, h, Int.sub_self, eq_comm] at hmn
    have hdiff := (Int.mul_eq_zero.mp hmn).resolve_right (factorization.2 (m + n))
    omega
#print axioms reduction_gate_ok
end EulerPentagonalDag.ReductionGate
