import Mathlib.Basic.Real.Basic

/-!
# Liokumovich–Marques–Neves (Ann. of Math. 2018) Min-Max Volume Spectrum Weyl Law Exponent in 4D (1/5)
CrowdSharp constant `geom-lmns-2018-minmax-weyl-law-4d-exp-1-5` (Differential Geometry & Minimal Surfaces).
-/

namespace SharpBounds

/-- Locked CrowdSharp specification for `geom-lmns-2018-minmax-weyl-law-4d-exp-1-5`: Yevgeny Liokumovich, Fernando Codá Marques & André Neves (Ann. of Math. 2018) proved Gromov's Weyl Law for the Almgren–Pitts min-max volume spectrum ω_p(M^m) ~ a(m−1) Vol(M)^{(m−1)/m} p^{1/m} (exponent 1/5 for ambient 5-manifolds / 1/4 for 4-manifolds; here ambient m = 5, hypersurface dim n = 4 gives p^{1/5}!), unlocking equidistribution (IMN 2018) and Antoine Song's 2018 proof of Yau's Conjecture for ALL closed manifolds! -/
def geom_lmn_weyl_exp_prop (C : ℝ) : Prop :=
  C = (1 : ℝ) / 5

end SharpBounds

namespace SharpBounds
theorem target_bound : geom_lmn_weyl_exp_prop (1/5 : ℝ) := rfl
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
