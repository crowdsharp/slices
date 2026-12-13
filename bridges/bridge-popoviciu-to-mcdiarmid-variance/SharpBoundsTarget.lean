/- CrowdSharp V8.89.0 — Locked Parametric Transfer Bridge Specification
   Bridge:   bridge-popoviciu-to-mcdiarmid-variance (popoviciu-bounded-variance-const -> mcdiarmid-bounded-diff-variance-factor)
   Formula:  C_McDiarmid = u  (1/4 -> 1/4)
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, zero sorry)
-/
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped Classical

namespace SharpBounds

/-- Locked transfer bridge predicate connecting `popoviciu-bounded-variance-const` to `mcdiarmid-bounded-diff-variance-factor` (1D base tensor step). -/
def target_bound : Prop :=
  ∀ (u : ℝ),
    (∀ (a b x0 x1 : ℝ), a ≤ b → a ≤ x0 → x0 ≤ b → a ≤ x1 → x1 ≤ b →
      ((1 / 2 : ℝ) * ((x0 - (x0 + x1) / 2) ^ 2 + (x1 - (x0 + x1) / 2) ^ 2)) ≤ u * ((b - a) ^ 2)) →
    (∀ (f0 f1 c : ℝ), 0 ≤ c → |f0 - f1| ≤ c →
      ((1 / 2 : ℝ) * (f0 ^ 2 + f1 ^ 2) - ((1 / 2 : ℝ) * (f0 + f1)) ^ 2) ≤ u * (c ^ 2))

theorem target_bridge : target_bound := by
  intro u h f0 f1 c _ hc
  have hh := h (min f0 f1) (min f0 f1+c) f0 f1
    (by linarith [abs_nonneg (f0-f1)]) (min_le_left _ _) (by
      rcases le_total f0 f1 with h01 | h10
      · rw [min_eq_left h01]; linarith [abs_nonneg (f0-f1)]
      · rw [min_eq_right h10]; linarith [(abs_le.mp hc).2])
    (min_le_right _ _) (by
      rcases le_total f0 f1 with h01 | h10
      · rw [min_eq_left h01]; linarith [(abs_le.mp hc).1]
      · rw [min_eq_right h10]; linarith [abs_nonneg (f0-f1)])
  rw [add_sub_cancel_left] at hh
  convert hh using 1 <;> ring

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bridge
