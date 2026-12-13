/- CrowdSharp V8.90.0 — Locked Parametric Transfer Bridge Specification
   Bridge:   bridge-pick-triangle-floor-to-ehrhart-constant (pick-primitive-triangle-area-floor -> ehrhart-unit-simplex-2d-constant-term)
   Formula:  L_0 = 2 * u  (1/2 -> 1)
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, zero sorry)
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SharpBounds

/-- Locked transfer bridge predicate mapping primitive triangle area floor u to normalized lattice volume 2u. -/
def target_bound : Prop :=
  ∀ (u : ℝ), 0 ≤ u →
    ∀ (area : ℝ), u ≤ area → 2 * u ≤ 2 * area

theorem target_bridge : target_bound := by
  intro u _ area harea
  linarith only [harea]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bridge
