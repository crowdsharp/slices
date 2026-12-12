import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith


namespace CrowdSharp.Lemmas

/-- Two-Point Chebyshev Monotone Correlation Lemma (Base of FKG) -/
noncomputable def lem_b60_fkg_two_point_product_spec : Prop :=
  ∀ a0 a1 b0 b1 : ℝ, a0 ≤ a1 → b0 ≤ b1 →
    ((a0 + a1) / 2) * ((b0 + b1) / 2) ≤ (a0 * b0 + a1 * b1) / 2

theorem target_lemma : lem_b60_fkg_two_point_product_spec := by
  intro a0 a1 b0 b1 ha hb
  nlinarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
