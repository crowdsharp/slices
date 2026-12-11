import Mathlib.Basic.Real.Basic

/-!
# Cheeger (1970) Riemannian Isoperimetric Spectral-Gap Constant (λ₁(M) ≥ (1/4) h(M)²)
CrowdSharp constant `geom-cheeger-1970-riemannian-spectral-quarter` (Differential Geometry & Spectral Geometry).
-/

namespace SharpBounds

/-- Locked CrowdSharp specification for `geom-cheeger-1970-riemannian-spectral-quarter`: Jeff Cheeger (1970, 'A lower bound for the smallest eigenvalue of the Laplacian') used the coarea formula and Cauchy–Schwarz on |∇(f²)| = 2|f||∇f| to prove λ₁(M) ≥ h(M)²/4—the continuous ancestor of Alon–Milman discrete expander theory and KLS convex geometry! -/
def geom_cheeger_quarter_prop (C : ℝ) : Prop :=
  C = (1 : ℝ) / 4

end SharpBounds

namespace SharpBounds
theorem target_bound : geom_cheeger_quarter_prop (1/4 : ℝ) := rfl
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
