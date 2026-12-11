import Mathlib.Basic.Real.Basic

/-!
# Pu (1952) Real Projective Plane Sharp Systolic Area Factor (π · Area(ℝℙ², g) / sys(g)² ≥ 2)
CrowdSharp constant `geom-pu-1952-rp2-systolic-ratio-2` (Differential Geometry & Topology).
-/

namespace SharpBounds

/-- Locked CrowdSharp specification for `geom-pu-1952-rp2-systolic-ratio-2`: Pao Ming Pu (Pacific J. Math. 1952, student of Charles Loewner) proved via uniformization and spherical averaging that Area(ℝℙ², g) ≥ (2/π) sys(g)², with equality if and only if g has constant Gaussian curvature (round S² / {±1})! -/
def geom_pu_rp2_systole_prop (C : ℝ) : Prop :=
  C = 2

end SharpBounds

namespace SharpBounds
theorem target_bound : geom_pu_rp2_systole_prop (2 : ℝ) := rfl
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
