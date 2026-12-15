/- CrowdSharp V8.89.0 — Locked Parametric Transfer Bridge Specification
   Bridge:   bridge-strong-convex-pl-to-contraction (strong-convexity-to-pl-dominance-const -> pl-gradient-contraction-rate-factor)
   Formula:  C_rate = u / 2  (2 -> 1)
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, zero sorry)
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped Classical

namespace SharpBounds

/-- Locked transfer bridge predicate connecting PL gradient-dominance factor u to linear contraction factor u / 2. -/
def target_bound : Prop :=
  ∀ (u : ℝ), 0 < u →
    ∀ (μ L f f_next f_star g2 : ℝ),
      0 < μ → μ ≤ L → f_star ≤ f_next → f_star ≤ f →
      u * μ * (f - f_star) ≤ g2 →
      f_next ≤ f - g2 / (2 * L) →
      (f_next - f_star) ≤ (1 - (u / 2) * (μ / L)) * (f - f_star)

theorem target_bridge : target_bound := by
  intro u hu μ L f fn fs g2 hμ hμL _ _ hg hnext
  have hL : 0 < L := hμ.trans_le hμL
  calc
    fn - fs ≤ (f - g2 / (2 * L)) - fs := sub_le_sub_right hnext fs
    _ ≤ f - u * μ * (f - fs) / (2 * L) - fs :=
      sub_le_sub_right (sub_le_sub_left (div_le_div_of_nonneg_right hg (by positivity)) f) fs
    _ = _ := by field_simp; ring

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bridge
