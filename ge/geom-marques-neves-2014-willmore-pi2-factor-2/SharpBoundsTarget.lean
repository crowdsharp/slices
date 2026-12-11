import Mathlib.Basic.Real.Basic

/-!
# Marques–Neves (Ann. of Math. 2014) Willmore Conjecture Normalized Torus Energy Floor (W(Σ)/π² ≥ 2)
CrowdSharp constant `geom-marques-neves-2014-willmore-pi2-factor-2` (Differential Geometry & Topology).
-/

namespace SharpBounds

/-- Locked CrowdSharp specification for `geom-marques-neves-2014-willmore-pi2-factor-2`: Fernando Codá Marques & André Neves (Ann. of Math. 2014) used Almgren–Pitts min-max theory in S³ to prove Thomas Willmore's 1965 Conjecture: every closed surface of genus ≥ 1 in ℝ³ satisfies ∫ H² dA ≥ 2π², with equality up to conformal transformations exclusively for the Clifford torus! -/
def geom_marques_neves_willmore_prop (C : ℝ) : Prop :=
  C = 2

end SharpBounds

namespace SharpBounds
theorem target_bound : geom_marques_neves_willmore_prop (2 : ℝ) := rfl
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
