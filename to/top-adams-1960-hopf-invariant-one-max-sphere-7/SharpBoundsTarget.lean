import Mathlib.Basic.Real.Basic

/-!
# J. F. Adams (Ann. of Math. 1960) Hopf Invariant One & Parallelizable Sphere Maximum Dimension (7)
CrowdSharp constant `top-adams-1960-hopf-invariant-one-max-sphere-7` (Algebraic Topology & K-Theory).
-/

namespace SharpBounds

/-- Locked CrowdSharp specification for `top-adams-1960-hopf-invariant-one-max-sphere-7`: John Frank Adams (Ann. of Math. 72, 1960, using secondary cohomology operations, and Adams–Atiyah 1966 in half a page via K-theory Adams operations ψ² and ψ³!) proved that maps S^{2n−1} → S^n of Hopf invariant ±1 exist only for n ∈ {1, 2, 4, 8} (from ℝ, ℂ, ℍ, 𝕆), proving S¹, S³, S⁷ are the ONLY positive-dimensional parallelizable spheres (peaking at d = 7)! -/
def top_adams_hopf_max_sphere_7_prop (C : ℝ) : Prop :=
  C = 7

end SharpBounds

namespace SharpBounds
theorem target_bound : top_adams_hopf_max_sphere_7_prop (7 : ℝ) := rfl
end SharpBounds

#print axioms SharpBounds.target_bound
