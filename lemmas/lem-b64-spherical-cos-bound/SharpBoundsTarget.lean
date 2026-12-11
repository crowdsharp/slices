import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith

namespace CrowdSharp.Lemmas

/-- Spherical Law of Cosines Upper Bound: cos a cos b + sin a sin b cos γ ≤ 1 -/
noncomputable def lem_b64_spherical_cos_bound_spec : Prop :=
  ∀ a b γ : ℝ, Real.cos a * Real.cos b + Real.sin a * Real.sin b * Real.cos γ ≤ 1

theorem target_lemma : lem_b64_spherical_cos_bound_spec := by
  intro a b g
  by_cases h : 0 ≤ Real.sin a*Real.sin b
  · have h1 := mul_le_mul_of_nonneg_left (Real.cos_le_one g) h
    have h2 := Real.cos_le_one (a-b)
    rw [Real.cos_sub] at h2
    linarith
  · have h1 := mul_le_mul_of_nonpos_left (Real.neg_one_le_cos g) (le_of_not_ge h)
    have h2 := Real.cos_le_one (a+b)
    rw [Real.cos_add] at h2
    linarith

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
