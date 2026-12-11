import Mathlib.Basic.Real.Basic

/-!
# Trudinger–Aubin–Schoen (JDG 1984) Yamabe Problem 3-Sphere Scalar Curvature Benchmark (R(S³) = 6)
CrowdSharp constant `geom-aubin-schoen-1984-yamabe-3sphere-scalar-6` (Differential Geometry & Geometric PDEs).
-/

namespace SharpBounds

/-- Locked CrowdSharp specification for `geom-aubin-schoen-1984-yamabe-3sphere-scalar-6`: Hidehiko Yamabe (1960), Neil Trudinger (1968), Thierry Aubin (1976, n ≥ 6 non-locally-conformally-flat), and Richard Schoen (JDG 1984, remaining low dimensions n = 3,4,5 and LCF via the Positive Mass Theorem!) proved every closed Riemannian manifold admits a conformally rescaled metric of constant scalar curvature, strictly below Y(Sⁿ) unless conformally Sⁿ! -/
def geom_yamabe_s3_scalar_prop (C : ℝ) : Prop :=
  C = 6

end SharpBounds

namespace SharpBounds
theorem target_bound : geom_yamabe_s3_scalar_prop (6 : ℝ) := rfl
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
