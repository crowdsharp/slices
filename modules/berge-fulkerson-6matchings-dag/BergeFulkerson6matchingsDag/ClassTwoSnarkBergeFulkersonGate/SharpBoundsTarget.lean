import BergeFulkerson6matchingsDag.Specs

open scoped Classical

namespace BergeFulkerson6matchingsDag.ClassTwoSnarkBergeFulkersonGate


theorem class_two_snark_bf_gate_ok : BergeFulkerson6matchingsDag.Specs.ClassTwoSnarkBergeFulkersonGateSpec := by
  intro hshake _ hsmall htail n m u v hloops hdeg hcuts
  change Specs.HasSixMatchingDoubleCover n m u v
  by_cases h : n ≤ 4
  · exact hsmall n m u v h hloops hdeg hcuts
  have hp := hshake n m u v hloops hdeg
  exact htail n m u v (by omega) hloops hdeg hcuts

end BergeFulkerson6matchingsDag.ClassTwoSnarkBergeFulkersonGate
