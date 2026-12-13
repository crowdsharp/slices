/- CrowdSharp V8.89.0 — Locked Parametric Transfer Bridge Specification
   Bridge:   bridge-chebyshev-sample-to-quarter-tail (chebyshev-quarter-error-sample-factor -> lll-d1-max-event-prob-threshold)
   Formula:  C_LLL1 = 1 / u  (4 -> 1/4)
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, zero sorry)
-/
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped Classical

namespace SharpBounds

/-- Locked transfer bridge predicate mapping Chebyshev sample factor u >= 4 to d=1 Local Lemma threshold 1/u <= 1/4. -/
def target_bound : Prop :=
  ∀ (u : ℝ), 4 ≤ u →
    ∀ p : ℝ, 0 ≤ p → p ≤ (1 / u) →
      ∃ x : ℝ, 0 ≤ x ∧ x < 1 ∧ p ≤ x * (1 - x)

theorem target_bridge : target_bound := by
  intro u hu p _ hp
  have hu0 : 0 < u := by linarith
  have hq : 1 / u ≤ (1 / 4 : ℝ) := one_div_le_one_div_of_le (by norm_num) hu
  refine ⟨1/2, by norm_num, by norm_num, ?_⟩
  have h := hp.trans hq
  linarith only [h]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bridge
