/- CrowdSharp V8.92.0 — Locked Parametric Transfer Bridge Specification
   Bridge:   bridge-chebyshev-synchronous-to-comonotone-ratio (chebyshev-synchronous-covariance-floor-factor -> chebyshev-comonotone-ratio-floor)
   Formula:  R_como = u  (1 -> 1)
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, zero sorry)
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped Classical

namespace SharpBounds

/-- Locked transfer bridge predicate dividing E[XY] >= u * E[X] * E[Y] by positive means E[X] * E[Y] > 0. -/
def target_bound : Prop :=
  ∀ (u exy ex ey : ℝ), 0 < ex → 0 < ey → u * (ex * ey) ≤ exy →
    u ≤ exy / (ex * ey)

theorem target_bridge : target_bound := by
  intro u exy ex ey hx hy h
  exact (le_div_iff₀ (mul_pos hx hy)).mpr h

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bridge
