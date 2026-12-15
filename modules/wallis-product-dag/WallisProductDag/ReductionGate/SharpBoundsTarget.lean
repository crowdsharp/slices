import WallisProductDag.Specs
namespace WallisProductDag.ReductionGate
open WallisProductDag.Specs
theorem reduction_gate_ok : ReductionGateSpec := by
  intro step lower upper n hn
  have h := step n
  rw [h.2]
  constructor
  · simpa only [mul_one] using mul_lt_mul_of_pos_left (lower n) h.1
  · simpa only [mul_assoc, mul_left_comm, mul_comm] using
      mul_lt_mul_of_pos_right (upper n hn) h.1
#print axioms reduction_gate_ok
end WallisProductDag.ReductionGate
