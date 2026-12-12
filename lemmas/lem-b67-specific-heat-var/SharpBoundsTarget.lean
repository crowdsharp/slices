import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring


namespace CrowdSharp.Lemmas

/-- 2-State Energy Variance Identity: p E₁² + (1-p) E₂² - (p E₁ + (1-p) E₂)² = p(1-p)(E₁ - E₂)² -/
noncomputable def lem_b67_specific_heat_var_spec : Prop :=
  ∀ p E1 E2 : ℝ, p * E1^2 + (1 - p) * E2^2 - (p * E1 + (1 - p) * E2)^2 = p * (1 - p) * (E1 - E2)^2

theorem target_lemma : lem_b67_specific_heat_var_spec := by
  intro p E₁ E₂
  ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
