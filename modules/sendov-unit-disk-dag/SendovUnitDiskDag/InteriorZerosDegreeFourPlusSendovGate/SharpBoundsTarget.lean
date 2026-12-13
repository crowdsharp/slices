import SendovUnitDiskDag.Specs

open scoped Classical

namespace SendovUnitDiskDag.InteriorZerosDegreeFourPlusSendovGate


theorem interior_deg4_sendov_gate_ok : SendovUnitDiskDag.Specs.InteriorZerosDegreeFourPlusSendovGateSpec := by
  intro hgauss hboundary hsmall hinterior n z w hn hz hderiv j
  by_cases h3 : n ≤ 3
  · exact hsmall n z w hn h3 hz hderiv j
  · by_cases hzero : ‖z j‖ = 0
    · have hzj : z j = 0 := norm_eq_zero.mp hzero
      let r : Fin (n - 1) := ⟨0, by omega⟩
      exact ⟨r, by simpa only [hzj, sub_zero] using hgauss n z w hn hz hderiv r⟩
    · by_cases hone : ‖z j‖ = 1
      · exact hboundary n z w hn hz hderiv j hone
      · exact hinterior n z w (by omega) hz hderiv j
          (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)) (lt_of_le_of_ne (hz j) hone)

end SendovUnitDiskDag.InteriorZerosDegreeFourPlusSendovGate
