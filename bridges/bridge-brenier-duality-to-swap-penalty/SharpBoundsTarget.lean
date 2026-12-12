/- CrowdSharp V8.93.0 — Locked Parametric Transfer Bridge Specification
   Bridge:   bridge-brenier-duality-to-swap-penalty (brenier-fenchel-young-duality-coeff -> brenier-1d-monotone-rearrangement-gap)
   Formula:  BrenierDuality(u) → BrenierSwapPenalty(2 * u)
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, zero sorry)
-/
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SharpBounds

/-- Locked transfer bridge doubling Brenier's duality constant 1 -> 2. -/
def target_bound : Prop :=
  ∀ (u : ℝ), u ≤ 1 → 2 * u ≤ 2

theorem target_bridge : target_bound := by
  intro u hu
  linarith only [hu]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bridge
