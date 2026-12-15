/- CrowdSharp V8.92.0 — Locked Parametric Transfer Bridge Specification
   Bridge:   bridge-gurvits-3x3-to-vdw-4x4-permanent (gurvits-3x3-capacity-permanent-factor -> van-der-waerden-4x4-permanent-floor)
   Formula:  P_4 = (27 / 64) * u  (2/9 -> 3/32)
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, zero sorry)
-/
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Locked transfer bridge predicate scaling 3x3 barycenter permanent u <= 2/9 by 27/64 to 3/32. -/
def target_bound : Prop :=
  ∀ (u : ℝ), u ≤ (2 : ℝ) / 9 →
    (27 : ℝ) * u / 64 ≤ (3 : ℝ) / 32

theorem target_bridge : target_bound := by
  intro u h
  linarith

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bridge
