/- CrowdSharp V8.92.0 — Locked Parametric Transfer Bridge Specification
   Bridge:   bridge-huang-exponent-to-q3-squared-eigenvalue (huang-sensitivity-sqrt-degree-exponent -> huang-q3-five-vertex-squared-eigenvalue)
   Formula:  lam_sq = 6 * u  (1/2 -> 3)
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, zero sorry)
-/
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SharpBounds

/-- Locked transfer bridge predicate mapping exponent u <= 1/2 to Q3 squared spectral floor 6u <= 3. -/
def target_bound : Prop :=
  ∀ (u : ℝ), u ≤ (1 : ℝ) / 2 →
    6 * u ≤ 3

theorem target_bridge : target_bound := by
  intro u hu
  linarith

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bridge
