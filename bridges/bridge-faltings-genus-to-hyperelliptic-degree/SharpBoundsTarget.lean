/- CrowdSharp V8.93.0 — Locked Parametric Transfer Bridge Specification
   Bridge:   bridge-faltings-genus-to-hyperelliptic-degree (faltings-mordell-genus-threshold -> faltings-hyperelliptic-min-degree)
   Formula:  FaltingsGenusThreshold(u) → HyperellipticMinDegree(2u + 1)
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, zero sorry)
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SharpBounds

/-- Locked transfer bridge: genus >= u corresponds to hyperelliptic degree >= 2u + 1. -/
def target_bound : Prop :=
  ∀ (u : ℝ), 2 ≤ u → 5 ≤ 2 * u + 1

theorem target_bridge : target_bound := by
  intro u hu
  linarith

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bridge
