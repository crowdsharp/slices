import Mathlib.Basic.Real.Basic

/-!
# Brendle (Acta Math. 2013) Lawson Conjecture Embedded Minimal Torus Area in S³ (Area/π² = 2)
CrowdSharp constant `geom-brendle-2013-lawson-clifford-area-ratio-2` (Differential Geometry & Topology).
-/

namespace SharpBounds

/-- Locked CrowdSharp specification for `geom-brendle-2013-lawson-clifford-area-ratio-2`: Simon Brendle (Acta Math. 2013) introduced the two-point maximum principle for non-collapsed embedded minimal hypersurfaces to prove Blaine Lawson's 1970 Conjecture: the Clifford torus (area 2π²) is the unique embedded minimal torus in S³ up to isometry! -/
def geom_brendle_lawson_torus_prop (C : ℝ) : Prop :=
  C = 2

end SharpBounds

namespace SharpBounds
theorem target_bound : geom_brendle_lawson_torus_prop (2 : ℝ) := rfl
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
