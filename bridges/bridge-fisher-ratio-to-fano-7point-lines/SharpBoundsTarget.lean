/- CrowdSharp V8.90.0 — Locked Parametric Transfer Bridge Specification
   Bridge:   bridge-fisher-ratio-to-fano-7point-lines (fisher-bibd-block-point-ratio-floor -> de-bruijn-erdos-n7-linear-space-lines)
   Formula:  b_7 = 7 * u  (1 -> 7)
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, zero sorry)
-/
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Locked transfer bridge predicate instantiating b >= u * v at v = 7 points. -/
def target_bound : Prop :=
  ∀ (u : ℝ), 0 ≤ u →
    ∀ (b : ℝ), u ≤ b / 7 → 7 * u ≤ b

theorem target_bridge : target_bound := by
  intro u _ b h
  linarith

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bridge
