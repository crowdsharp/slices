/- CrowdSharp V8.92.0 — Locked Parametric Transfer Bridge Specification
   Bridge:   bridge-parity-growth-base-to-4bit-cnf-tangent (parity-exact-cnf-clause-growth-base -> parity-4bit-exact-cnf-clauses)
   Formula:  M_4 = 12 * u - 16  (2 -> 8, via u^3 - (12u - 16) = (u - 2)^2 (u + 4) >= 0)
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, zero sorry)
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped Classical

namespace SharpBounds

/-- Locked transfer bridge predicate proving 12u - 16 <= u^3 for all u >= 0, tight at u = 2 (8 = 8). -/
def target_bound : Prop :=
  ∀ (u m : ℝ), 0 ≤ u → u ^ 3 ≤ m →
    12 * u - 16 ≤ m

theorem target_bridge : target_bound := by
  intro u m hu h
  have hfactor := mul_nonneg (sq_nonneg (u - 2)) (by linarith : 0 ≤ u + 4)
  nlinarith only [hfactor, h]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bridge
