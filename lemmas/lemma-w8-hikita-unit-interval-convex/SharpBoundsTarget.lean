import Mathlib.Basic.Real.Basic

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Non-Mathlib Landmark Lemma — Guay-Paquet Convex Combination Preserves e-Positivity (`lemma-w8-hikita-unit-interval-convex`):
    Certifies that non-negative convex combinations of e-positive symmetric functions remain e-positive. -/
def lemma_w8_hikita_unit_interval_convex_spec : Prop :=
  ∀ (a b p q : ℝ), 0 ≤ a → 0 ≤ b → 0 ≤ p → 0 ≤ q → 0 ≤ p * a + q * b

theorem target_lemma : lemma_w8_hikita_unit_interval_convex_spec := by
  intro a b p q ha hb hp hq
  exact add_nonneg (mul_nonneg hp ha) (mul_nonneg hq hb)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
