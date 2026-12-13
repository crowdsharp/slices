/- CrowdSharp V8.92.0 — Locked Parametric Transfer Bridge Specification
   Bridge:   bridge-baranyai-k6-3unif-to-k8-4unif-factors (baranyai-k6-3uniform-one-factors -> baranyai-k8-4uniform-one-factors)
   Formula:  F_84 = (7 / 2) * u  (10 -> 35)
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, zero sorry)
-/
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SharpBounds

/-- Locked transfer bridge predicate scaling C(5,2) >= u by 7/2 to C(7,3) >= (7/2) u. -/
def target_bound : Prop :=
  ∀ (u : ℝ), u ≤ (Nat.choose 5 2 : ℝ) →
    (7 : ℝ) * u / 2 ≤ (Nat.choose 7 3 : ℝ)

theorem target_bridge : target_bound := by
  intro u hu
  norm_num [Nat.choose] at hu ⊢
  linarith only [hu]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bridge
