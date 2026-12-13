import KalaiSymmetricFacesDag.Specs

open scoped Classical

namespace KalaiSymmetricFacesDag.DimThreePlusKalaiFacesGate

open KalaiSymmetricFacesDag.Specs

theorem d3_plus_kalai_faces_gate_ok : KalaiSymmetricFacesDag.Specs.DimThreePlusKalaiFacesGateSpec := by
  intro h1 h2 h3 d V hd
  rcases (show d = 1 ∨ d = 2 ∨ 3 ≤ d by omega) with rfl | rfl | h
  · exact h1 V
  · exact h2 V
  · exact h3 d V h

end KalaiSymmetricFacesDag.DimThreePlusKalaiFacesGate
