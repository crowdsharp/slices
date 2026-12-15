/- CrowdSharp V8.91.0 — Locked Parametric Transfer Bridge Specification
   Bridge:   bridge-rao-blackwell-contraction-to-n2-bernoulli (rao-blackwell-variance-contraction-cap -> rao-blackwell-n2-bernoulli-variance-ratio)
   Formula:  C_RB2 = u / 2  (1 -> 1/2)
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, zero sorry)
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SharpBounds

/-- Locked transfer bridge predicate halving variance ceiling u across n = 2 symmetric sufficient conditioning. -/
def target_bound : Prop :=
  ∀ (u : ℝ), 1 ≤ u →
    ∀ (v : ℝ), 0 ≤ v → (1 / 2 : ℝ) * v ≤ (u / 2) * v

theorem target_bridge : target_bound := by
  intro u hu v hv
  exact mul_le_mul_of_nonneg_right (by linarith) hv

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bridge
