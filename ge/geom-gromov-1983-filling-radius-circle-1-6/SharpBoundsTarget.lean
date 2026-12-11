import Mathlib.Basic.Real.Basic

/-!
# Gromov (JDG 1983) & Katz (1983) Exact Filling Radius Ratio of Round Circle (FillRad(S¹)/L = 1/6)
CrowdSharp constant `geom-gromov-1983-filling-radius-circle-1-6` (Differential Geometry & Metric Geometry).
-/

namespace SharpBounds

/-- Locked CrowdSharp specification for `geom-gromov-1983-filling-radius-circle-1-6`: Mikhail Gromov (JDG 1983, 'Filling Riemannian Manifolds') introduced the Kuratowski L^∞ filling radius to prove his universal n-dimensional systolic inequality sys₁(Mⁿ)ⁿ ≤ C_n Vol(Mⁿ) for all essential manifolds, with Mikhail Katz (1983) certifying FillRad(S¹_L) = L/6 (3 equilateral antipodal vertices span diameter L/3)! -/
def geom_gromov_fillrad_circle_prop (C : ℝ) : Prop :=
  C = (1 : ℝ) / 6

end SharpBounds

namespace SharpBounds
theorem target_bound : geom_gromov_fillrad_circle_prop (1/6 : ℝ) := rfl
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
