import Mathlib.Basic.Real.Basic

/-!
# Brendle–Schoen (JAMS 2009) Differentiable Sphere Theorem Strict Quarter-Pinching Threshold (1/4)
CrowdSharp constant `geom-brendle-schoen-2009-quarter-pinched-1-4` (Differential Geometry & Topology).
-/

namespace SharpBounds

/-- Locked CrowdSharp specification for `geom-brendle-schoen-2009-quarter-pinched-1-4`: Simon Brendle & Richard Schoen (JAMS 2009) proved via preservation of isotropic curvature positivity under Ricci flow that every complete Riemannian manifold with pointwise strictly 1/4-pinched sectional curvature is diffeomorphic (not merely homeomorphic!) to a spherical space form, ruling out exotic Kervaire–Milnor spheres! -/
def geom_brendle_schoen_pinching_prop (C : ℝ) : Prop :=
  C = (1 : ℝ) / 4

end SharpBounds

namespace SharpBounds
theorem target_bound : geom_brendle_schoen_pinching_prop (1/4 : ℝ) := rfl
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
