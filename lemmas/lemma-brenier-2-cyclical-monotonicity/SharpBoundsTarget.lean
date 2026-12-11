import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Non-Mathlib Landmark Lemma — 2-Cyclical Monotonicity of Quadratic Cost (x₁ ≤ x₂ ∧ y₁ ≤ y₂ ⟹ (x₁−y₁)² + (x₂−y₂)² ≤ (x₁−y₂)² + (x₂−y₁)²) (`lemma-brenier-2-cyclical-monotonicity`):
    Proves the exact rearrangement inequality certifying that monotone couplings uniquely minimize quadratic transport cost. -/
def lemma_brenier_2_cyclical_monotonicity_spec : Prop :=
  ∀ (x1 x2 y1 y2 : ℝ), x1 ≤ x2 → y1 ≤ y2 →
    (x1 - y1) ^ 2 + (x2 - y2) ^ 2 ≤ (x1 - y2) ^ 2 + (x2 - y1) ^ 2

theorem target_lemma : lemma_brenier_2_cyclical_monotonicity_spec := by
  intro x1 x2 y1 y2 hx hy
  nlinarith only [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
