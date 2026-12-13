import CompressedSensingCoherenceDag.Specs

open scoped Classical

namespace CompressedSensingCoherenceDag.ReductionGate


theorem reduction_gate_ok : CompressedSensingCoherenceDag.Specs.ReductionGateSpec := by
  classical
  intro coord strict split m N s μ Φ x y hs hμ hsmall hnorm hpair hcard hmeas hne
  let h : Fin N → ℝ := fun j => y j - x j
  let S := Finset.univ.filter (fun j : Fin N => x j ≠ 0)
  have hz (r : Fin m) : (∑ j : Fin N, Φ r j * h j) = 0 := by
    simp only [h, mul_sub, Finset.sum_sub_distrib, hmeas r, sub_self]
  have hnonzero : ∃ j, h j ≠ 0 := by
    obtain ⟨j, hj⟩ := hne
    exact ⟨j, sub_ne_zero.mpr hj⟩
  exact split N x y (strict N s μ h S hs hμ hsmall hcard hnonzero
    (coord m N μ Φ h hμ hnorm hpair hz))

end CompressedSensingCoherenceDag.ReductionGate
