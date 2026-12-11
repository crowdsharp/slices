import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Non-Mathlib Landmark Lemma — Schwarzschild Spatial Metric Has Positive ADM Mass m > 0 (`lemma-w8-sy-schwarzschild-mass-positive`):
    Verifies the conformal factor (1 + m/(2r))⁴ > 1 of the zero-scalar-curvature Schwarzschild model. -/
def lemma_w8_sy_schwarzschild_mass_positive_spec : Prop :=
  ∀ (m r : ℝ), 0 < m → 0 < r → 1 < (1 + m / (2 * r)) ^ 4

theorem target_lemma : lemma_w8_sy_schwarzschild_mass_positive_spec := by
  intro m r hm hr
  have h : (1 : ℝ) < 1 + m / (2 * r) :=
    lt_add_of_pos_right 1 (div_pos hm (mul_pos two_pos hr))
  simpa only [one_pow] using pow_lt_pow_left₀ h zero_le_one (n := 4) (by decide)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
