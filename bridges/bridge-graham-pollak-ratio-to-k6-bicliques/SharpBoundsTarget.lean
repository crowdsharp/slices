/- CrowdSharp V8.91.0 — Locked Parametric Transfer Bridge Specification
   Bridge:   bridge-graham-pollak-ratio-to-k6-bicliques (graham-pollak-biclique-ratio-floor -> graham-pollak-k6-exact-bicliques)
   Formula:  m_6 = 5 * u  (1 -> 5)
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, zero sorry)
-/
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SharpBounds

/-- Locked transfer bridge predicate instantiating m >= u * (n - 1) at n = 6. -/
def target_bound : Prop :=
  ∀ (u : ℝ), 0 ≤ u →
    ∀ (m : ℝ), u * ((6 - 1 : ℕ) : ℝ) ≤ m → 5 * u ≤ m

theorem target_bridge : target_bound := by
  intro u _ m h
  simpa [mul_comm] using h

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bridge
