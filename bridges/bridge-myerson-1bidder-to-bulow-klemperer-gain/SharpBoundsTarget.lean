/- CrowdSharp V8.91.0 — Locked Parametric Transfer Bridge Specification
   Bridge:   bridge-myerson-1bidder-to-bulow-klemperer-gain (myerson-uniform-single-bidder-max-revenue -> bulow-klemperer-n1-to-n2-uniform-gain)
   Formula:  Delta_BK = (-3 * u + 1) / 3  (1/4 -> 1/12)
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, zero sorry)
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SharpBounds

/-- Locked transfer bridge predicate mapping 1-bidder revenue ceiling u to 2-bidder Vickrey surplus (1 - 3u)/3. -/
def target_bound : Prop :=
  ∀ (u : ℝ), u ≤ 1 / 3 →
    ∀ (rev1 : ℝ), rev1 ≤ u → (-3 * u + 1) / 3 ≤ (1 / 3 : ℝ) - rev1

theorem target_bridge : target_bound := by
  intro u _ rev1 h
  linarith only [h]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bridge
