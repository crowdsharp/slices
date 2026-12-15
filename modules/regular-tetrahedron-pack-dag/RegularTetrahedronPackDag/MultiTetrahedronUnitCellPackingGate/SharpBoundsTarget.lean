import RegularTetrahedronPackDag.Specs

namespace RegularTetrahedronPackDag.MultiTetrahedronUnitCellPackingGate

open Specs

theorem m2_plus_tet_packing_gate_ok : MultiTetrahedronUnitCellPackingGateSpec := by
  intro single multi m L rot tr hm hdet hrot hsep
  by_cases hm2 : 2 ≤ m
  · exact multi m L rot tr hm2 hdet hrot hsep
  · obtain rfl : m = 1 := by omega
    simpa only [Nat.cast_one] using single L rot tr hdet hrot hsep

#print axioms m2_plus_tet_packing_gate_ok

end RegularTetrahedronPackDag.MultiTetrahedronUnitCellPackingGate
