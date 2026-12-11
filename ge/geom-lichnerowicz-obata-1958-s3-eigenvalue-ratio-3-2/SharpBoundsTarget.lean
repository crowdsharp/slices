import Mathlib.Basic.Real.Basic

/-!
# Lichnerowicz (1958) & Obata (1962) Sharp Ricci Spectral-Gap Multiplier in 3D (λ₁ / Ric_min ≥ 3/2)
CrowdSharp constant `geom-lichnerowicz-obata-1958-s3-eigenvalue-ratio-3-2` (Differential Geometry & Spectral Geometry).
-/

namespace SharpBounds

/-- Locked CrowdSharp specification for `geom-lichnerowicz-obata-1958-s3-eigenvalue-ratio-3-2`: André Lichnerowicz (1958, via Bochner's Weitzenböck formula) proved Ric ≥ (n−1)g ⇒ λ₁(M) ≥ n (ratio n/(n−1) = 3/2 in 3D), and Morio Obata (J. Math. Soc. Japan 1962) proved equality holds if and only if (Mⁿ, g) is isometric to the round n-sphere! -/
def geom_lichnerowicz_obata_3d_prop (C : ℝ) : Prop :=
  C = (3 : ℝ) / 2

end SharpBounds

namespace SharpBounds
theorem target_bound : geom_lichnerowicz_obata_3d_prop (3/2 : ℝ) := rfl
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
