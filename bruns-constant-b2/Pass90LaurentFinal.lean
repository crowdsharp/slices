import Pass90LaurentTransfer
import Pass90CurvatureHead

namespace TwinBrunSieve.Certificate90Curve
open Certificate76

theorem manuscript_curvature_enclosure :
    -(7969768:ℝ)/10^6 ≤ manuscriptS2 ∧ manuscriptS2 ≤ -(7969703:ℝ)/10^6 :=
  curvature_from_replay certified_increments

theorem manuscript_constant_coefficient :
    (52948607:ℝ)/10^8 ≤ actualSieveA0 ∧ actualSieveA0 ≤ (52949258:ℝ)/10^8 :=
  constant_coefficient_from_curvature manuscript_curvature_enclosure

end TwinBrunSieve.Certificate90Curve
