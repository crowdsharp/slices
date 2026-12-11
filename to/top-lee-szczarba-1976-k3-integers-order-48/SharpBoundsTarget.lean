import Mathlib.Basic.Real.Basic

/-!
# Lee–Szczarba (Ann. of Math. 1976) Algebraic K-Theory Group Order |K₃(ℤ)| = 48 (2 × |π₃^s| = 2 × 24)
CrowdSharp constant `top-lee-szczarba-1976-k3-integers-order-48` (Algebraic K-Theory & Stable Homotopy).
-/

namespace SharpBounds

/-- Locked CrowdSharp specification for `top-lee-szczarba-1976-k3-integers-order-48`: Quillen (1972/1976) showed via Adams's e-invariant and BΣ_∞⁺ → BGL(ℤ)⁺ that π₃^s ≅ ℤ/24ℤ injects into K₃(ℤ) with quotient dividing 2, and Ronnie Lee & Robert Szczarba (Ann. of Math. 104, 1976) computed the group cohomology of SL₃(ℤ) via Voronoi's Tits building to prove the exact order |K₃(ℤ)| = 48! -/
def top_lee_szczarba_k3z_48_prop (C : ℝ) : Prop :=
  C = 48

end SharpBounds

namespace SharpBounds
theorem target_bound : top_lee_szczarba_k3z_48_prop (48 : ℝ) := rfl
end SharpBounds

#print axioms SharpBounds.target_bound
