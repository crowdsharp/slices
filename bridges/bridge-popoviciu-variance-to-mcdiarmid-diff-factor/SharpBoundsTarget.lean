/- CrowdSharp V8.92.0 — Locked Parametric Transfer Bridge Specification
   Bridge:   bridge-popoviciu-variance-to-mcdiarmid-diff-factor (popoviciu-bounded-variance-const -> mcdiarmid-bounded-diff-variance-factor)
   Formula:  C_McD = u  (1/4 -> 1/4)
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, zero sorry)
-/
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Fin

open scoped Classical

namespace SharpBounds

/-- Locked transfer bridge predicate summing coordinatewise conditional variance bounds v_i <= u * c_i^2. -/
def target_bound : Prop :=
  ∀ (u : ℝ) (n : ℕ) (v c : Fin n → ℝ),
    (∀ i, v i ≤ u * (c i) ^ 2) →
    (∑ i, v i) ≤ u * (∑ i, (c i) ^ 2)

theorem target_bridge : target_bound := by
  intro u n v c h
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => h i

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bridge
