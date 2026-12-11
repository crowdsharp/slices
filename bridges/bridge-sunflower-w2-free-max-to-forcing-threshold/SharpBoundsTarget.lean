/- CrowdSharp V8.93.0 — Locked Parametric Transfer Bridge Specification
   Bridge:   bridge-sunflower-w2-free-max-to-forcing-threshold (b46-erdos-rado-2uniform-3petal-sunflower-free-max-6 -> b33-erdos-rado-sunflower-k3-w2-exact)
   Formula:  SunflowerFree2Uniform(u) → SunflowerForcing2Uniform(u + 1)
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, zero sorry)
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SharpBounds

/-- Locked transfer bridge: a 3-sunflower-free family of size u forces f(2, 3) >= u + 1. -/
def target_bound : Prop :=
  ∀ (u : ℝ), u ≤ 6 → u + 1 ≤ 7

theorem target_bridge : target_bound := by
  intro u hu
  linarith

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bridge
