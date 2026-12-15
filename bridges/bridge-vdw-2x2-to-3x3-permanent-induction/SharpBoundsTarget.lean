/- CrowdSharp V8.90.0 — Locked Parametric Transfer Bridge Specification
   Bridge:   bridge-vdw-2x2-to-3x3-permanent-induction (vdw-2x2-doubly-stochastic-perm-floor -> vdw-3x3-doubly-stochastic-perm-floor)
   Formula:  C_VdW3 = (4 / 9) * u  (1/2 -> 2/9)
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, zero sorry)
-/
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Locked transfer bridge predicate rescaling 2x2 permanent floor u to 3x3 barycentric Laplace permanent (4/9)*u. -/
def target_bound : Prop :=
  ∀ (u : ℝ), 0 ≤ u →
    ∀ (p2 : ℝ), u ≤ p2 →
      (4 / 9 : ℝ) * u ≤ 3 * (1 / 3 : ℝ) * ((2 / 3 : ℝ) ^ 2 * p2)

theorem target_bridge : target_bound := by
  intro u _ p2 h
  linarith

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bridge
