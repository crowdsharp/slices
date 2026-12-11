/- CrowdSharp V8.2.0 — Locked Parametric Transfer Bridge Specification
   Bridge:   bridge-jacobsthal-poly-to-h612 (jacobsthal-poly-5-2 -> jacobsthal-h612-cap)
   Formula:  h(612) \le 9{,}265{,}706 \, C \qquad (612^{5/2} < 9{,}265{,}706)
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, zero sorry)
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace SharpBounds

/-- Locked transfer bridge predicate connecting `jacobsthal-poly-5-2` to `jacobsthal-h612-cap`. -/
def target_bound : Prop :=
  ∀ (u : ℝ), (0 ≤ u) → (612 : ℝ) ^ (5 / 2 : ℝ) ≤ 9265706 → u * (612 : ℝ) ^ (5 / 2 : ℝ) ≤ 9265706 * u

theorem target_bridge : target_bound := by
  intro u hu h
  simpa only [mul_comm u 9265706] using mul_le_mul_of_nonneg_left h hu

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bridge
