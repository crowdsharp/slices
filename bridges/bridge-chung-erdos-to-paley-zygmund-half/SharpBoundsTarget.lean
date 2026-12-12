/- CrowdSharp V8.90.0 — Locked Parametric Transfer Bridge Specification
   Bridge:   bridge-chung-erdos-to-paley-zygmund-half (chung-erdos-second-moment-positivity-factor -> paley-zygmund-half-mean-factor)
   Formula:  C_PZ = u / 4  (1 -> 1/4)
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, zero sorry)
-/
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped Classical

namespace SharpBounds

/-- Locked transfer bridge predicate mapping Chung-Erdos positivity factor u to Paley-Zygmund half-mean factor u / 4. -/
def target_bound : Prop :=
  ∀ (u : ℝ), 0 ≤ u →
    ∀ (mu ez2 ew ew2 p : ℝ), 0 < mu → 0 < ez2 → 0 < ew2 →
      mu / 2 ≤ ew → ew2 ≤ ez2 →
      u * (ew ^ 2 / ew2) ≤ p →
      (u / 4) * (mu ^ 2 / ez2) ≤ p

theorem target_bridge : target_bound := by
  intro u hu mu ez2 ew ew2 p hmu hez2 hew2 hmean hsecond hp
  have hhalf : 0 ≤ mu / 2 := by linarith
  have hsq : mu^2/4 ≤ ew^2 := by
    have h := mul_self_le_mul_self hhalf hmean
    nlinarith only [h]
  calc
    _ = u * ((mu^2/4)/ez2) := by ring
    _ ≤ u * (ew^2/ez2) := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hsq hez2.le) hu
    _ ≤ u * (ew^2/ew2) := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (sq_nonneg _) hew2 hsecond) hu
    _ ≤ p := hp

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bridge
