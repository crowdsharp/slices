/- CrowdSharp V8.93.0 — Locked Parametric Transfer Bridge Specification
   Bridge:   bridge-cheeger-lower-to-buser-upper-coeff (cheeger-continuous-lower-coeff -> buser-discrete-upper-cheeger-coeff)
   Formula:  CheegerCoeff(u) → BuserUpperCoeff(8 * u)
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, zero sorry)
-/
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SharpBounds

/-- Locked transfer bridge mapping Cheeger's 1/4 to Buser's discrete factor 2. -/
def target_bound : Prop :=
  ∀ (u : ℝ), u ≤ (1 : ℝ) / 4 → 8 * u ≤ 2

theorem target_bridge : target_bound := by
  intro u h
  linarith only [h]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bridge
