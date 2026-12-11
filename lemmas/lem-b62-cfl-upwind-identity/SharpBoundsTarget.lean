import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.LinearCombination


namespace CrowdSharp.Lemmas

/-- Upwind Amplification Identity: (1 - ν + ν cos θ)² + (ν sin θ)² = 1 - 2ν(1-ν)(1-cos θ) -/
noncomputable def lem_b62_cfl_upwind_identity_spec : Prop :=
  ∀ ν θ : ℝ,
    (1 - ν + ν * Real.cos θ) ^ 2 + (ν * Real.sin θ) ^ 2 = 1 - 2 * ν * (1 - ν) * (1 - Real.cos θ)

theorem target_lemma : lem_b62_cfl_upwind_identity_spec := by
  intro ν θ
  linear_combination ν^2 * (Real.sin_sq_add_cos_sq θ)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
