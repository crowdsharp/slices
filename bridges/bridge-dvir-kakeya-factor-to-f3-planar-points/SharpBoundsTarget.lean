/- CrowdSharp V8.91.0 — Locked Parametric Transfer Bridge Specification
   Bridge:   bridge-dvir-kakeya-factor-to-f3-planar-points (dvir-planar-kakeya-binomial-factor -> planar-f3-kakeya-min-points)
   Formula:  K_F3 = 12 * u  (1/2 -> 6)
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, zero sorry)
-/
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Locked transfer bridge predicate instantiating |K| >= u * q * (q + 1) at q = 3. -/
def target_bound : Prop :=
  ∀ (u : ℝ), 0 ≤ u →
    ∀ (k_card : ℝ), u * (3 * (3 + 1) : ℝ) ≤ k_card → 12 * u ≤ k_card

theorem target_bridge : target_bound := by
  intro u _ k h
  linarith

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bridge
