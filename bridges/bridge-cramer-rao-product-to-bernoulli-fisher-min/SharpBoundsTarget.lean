/- CrowdSharp V8.91.0 — Locked Parametric Transfer Bridge Specification
   Bridge:   bridge-cramer-rao-product-to-bernoulli-fisher-min (cramer-rao-fisher-product-floor -> bernoulli-fisher-information-min-four)
   Formula:  I_min = 4 * u  (1 -> 4)
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, zero sorry)
-/
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Locked transfer bridge predicate deriving I(p) >= 4u from p(1-p)*I(p) >= u on (0, 1). -/
def target_bound : Prop :=
  ∀ (u : ℝ), 0 ≤ u →
    ∀ (p info : ℝ), 0 < p → p < 1 → 0 ≤ info →
      u ≤ (p * (1 - p)) * info →
      4 * u ≤ info

theorem target_bridge : target_bound := by
  intro u _ p info _ _ hi hp
  have hvar : p * (1 - p) ≤ 1/4 := by nlinarith [sq_nonneg (p - 1/2)]
  have hprod := hp.trans (mul_le_mul_of_nonneg_right hvar hi)
  linarith only [hprod]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bridge
