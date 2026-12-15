import RegularTetrahedronPackDag.Specs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace RegularTetrahedronPackDag.SeparatingPlaneSymmetryAdapter

open Specs

theorem sep_plane_3d_symm_ok : SeparatingPlaneSymmetryAdapterSpec := by
  intro A B h
  obtain ⟨n, c, ⟨j, hj⟩, hA, hB⟩ := h
  refine ⟨fun i => -n i, -c, ⟨j, neg_ne_zero.mpr hj⟩, ?_, ?_⟩
  · intro v
    simpa [neg_mul, Finset.sum_neg_distrib] using neg_le_neg (hB v)
  · intro u
    simpa [neg_mul, Finset.sum_neg_distrib] using neg_le_neg (hA u)

#print axioms sep_plane_3d_symm_ok

end RegularTetrahedronPackDag.SeparatingPlaneSymmetryAdapter
