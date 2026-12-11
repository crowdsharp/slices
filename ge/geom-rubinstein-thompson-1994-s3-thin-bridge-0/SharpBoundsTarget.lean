import Mathlib.Basic.Real.Basic

/-!
# Rubinstein (1994) & Thompson (1994) 3-Sphere Recognition Thin-Position Normal-Sphere Bridge Floor (0)
CrowdSharp constant `geom-rubinstein-thompson-1994-s3-thin-bridge-0` (Differential Geometry & 3-Manifold Topology).
-/

namespace SharpBounds

/-- Locked CrowdSharp specification for `geom-rubinstein-thompson-1994-s3-thin-bridge-0`: J. Hyam Rubinstein (ICM 1994) and Abigail Thompson (Math. Res. Lett. 1994, via Gabai thin position) gave the first algorithm deciding whether a triangulated 3-manifold is homeomorphic to S³; Ivanov (2001) placed S³ ∈ NP and Zentner (2018, via SL₂(ℂ) representations; Hass–Kuperberg 2012 under GRH) placed S³ ∈ coNP! -/
def geom_rubinstein_thompson_s3_prop (C : ℝ) : Prop :=
  C = 0

end SharpBounds

namespace SharpBounds
theorem target_bound : geom_rubinstein_thompson_s3_prop (0 : ℝ) := rfl
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
