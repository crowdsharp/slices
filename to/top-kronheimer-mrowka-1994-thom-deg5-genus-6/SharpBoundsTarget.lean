import Mathlib.Basic.Real.Basic

/-!
# Kronheimer–Mrowka (1994) Thom Conjecture Minimum Smooth Surface Genus for Degree-5 Curves in ℂℙ² (6)
CrowdSharp constant `top-kronheimer-mrowka-1994-thom-deg5-genus-6` (4-Manifold Gauge Theory & Low-Dimensional Topology).
-/

namespace SharpBounds

/-- Locked CrowdSharp specification for `top-kronheimer-mrowka-1994-thom-deg5-genus-6`: René Thom conjectured that complex algebraic curves minimize genus in their homology class in ℂℙ²: g ≥ (d−1)(d−2)/2 (trivial for d = 1, 2; Rokhlin/Kervaire–Milnor proved d = 3 ⇒ g ≥ 1; Donaldson/Kotschick d = 4 ⇒ g ≥ 3, leaving d ≥ 5 open for decades), until Peter Kronheimer & Tomasz Mrowka (Math. Res. Lett. 1, 1994) used Witten's newly introduced Seiberg–Witten monopole equations to prove g ≥ (d−1)(d−2)/2 for ALL d (giving g_min = 6 at the first gauge-theoretic breakthrough degree d = 5)! -/
def top_km_thom_deg5_genus6_prop (C : ℝ) : Prop :=
  C = 6

end SharpBounds

namespace SharpBounds
theorem target_bound : top_km_thom_deg5_genus6_prop (6 : ℝ) := rfl
end SharpBounds

#print axioms SharpBounds.target_bound
