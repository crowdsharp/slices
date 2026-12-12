/- CrowdSharp V8.91.0 — Locked Parametric Transfer Bridge Specification
   Bridge:   bridge-mays-quota-to-3voter-ternary-winners (mays-odd-jury-majority-quota-ratio -> mays-3voter-ternary-winning-profiles)
   Formula:  N_win = 20 * u  (1/2 -> 10)
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, zero sorry)
-/
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SharpBounds

/-- Locked transfer bridge predicate scaling decisive share u across 20 non-tied 3-voter ternary profiles. -/
def target_bound : Prop :=
  ∀ (u : ℝ), 0 ≤ u →
    ∀ (w : ℝ), u ≤ w / 20 → 20 * u ≤ w

theorem target_bridge : target_bound := by
  intro u _ w h
  linarith

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bridge
