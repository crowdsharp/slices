import Mathlib.Basic.Real.Basic

/-!
# Perelman (2003) & Colding–Minicozzi (JAMS 2005) Finite-Time Ricci-Flow Extinction Dimension 3
CrowdSharp constant `geom-perelman-2003-finite-extinction-3sphere-dim-3` (Differential Geometry & Topology).
-/

namespace SharpBounds

/-- Locked CrowdSharp specification for `geom-perelman-2003-finite-extinction-3sphere-dim-3`: Grigori Perelman (arXiv:math/0307245, 2003) and Tobias Colding & William Minicozzi (JAMS 2005) proved via min-max width of sweepouts by 2-spheres that Ricci flow with surgery on any closed simply connected 3-manifold goes extinct in finite time, implying M³ is diffeomorphic to S³ (the 3D Poincaré Conjecture)! -/
def geom_perelman_extinction_dim_prop (C : ℝ) : Prop :=
  C = 3

end SharpBounds

namespace SharpBounds
theorem target_bound : geom_perelman_extinction_dim_prop (3 : ℝ) := rfl
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
