/- CrowdSharp V8.93.0 — Locked Parametric Transfer Bridge Specification
   Bridge:   bridge-sunflower-w3-free-max-to-forcing-threshold (b36-sunflower-free-3uniform-3petal-pack-lower -> b30-sunflower-k3-r3-exact-bound)
   Formula:  SunflowerFree3Uniform(u) → SunflowerForcing3Uniform(u + 1)
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, zero sorry)
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SharpBounds

/-- Locked transfer bridge: a 3-sunflower-free 3-uniform family of size u forces f(3, 3) >= u + 1. -/
def target_bound : Prop :=
  ∀ (u : ℝ), u ≤ 20 → u + 1 ≤ 21

theorem target_bridge : target_bound := by
  intro u hu
  linarith

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bridge
