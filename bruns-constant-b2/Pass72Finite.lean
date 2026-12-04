import Pass72MeshTransfer
import Pass72MeshData
import Pass72EulerFinite

namespace TwinBrunSieve.Certificate72
open Certificate70
theorem finite_moment_increments {z : Nat → ℝ} (hz : UpperLogs z) :
    slopeSum z 1800005-slopeSum z 179999 ≤ (10312374415:ℝ)/10^15 ∧
    curveSum z 1800005-curveSum z 179999 ≤ (530492795469:ℝ)/10^15 :=
  checked_mesh.moment_bounds hz
end TwinBrunSieve.Certificate72


