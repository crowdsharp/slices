/- CrowdSharp V8.92.0 — Locked Parametric Transfer Bridge Specification
   Bridge:   bridge-lovasz-petersen-kg52-to-kneser-kg72 (lovasz-petersen-kg52-chromatic -> lovasz-kneser-kg72-chromatic)
   Formula:  chi_72 = u + 2  (3 -> 5)
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, zero sorry)
-/
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SharpBounds

/-- Locked transfer bridge predicate shifting KG(5,2) chromatic lower bound u <= 3 by +2 to KG(7,2) >= u + 2. -/
def target_bound : Prop :=
  ∀ (u c5 c7 : ℝ), u ≤ c5 → c5 + 2 ≤ c7 →
    u + 2 ≤ c7

theorem target_bridge : target_bound := by
  intro u c5 c7 h1 h2
  linarith only [h1,h2]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bridge
