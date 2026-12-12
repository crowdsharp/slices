import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith


namespace CrowdSharp.Lemmas

/-- Jacobi Maximum Power Transfer Identity: (R_S + R_L)² - 4 R_S R_L = (R_S - R_L)² ≥ 0 -/
noncomputable def lem_b67_jacobi_power_sq_spec : Prop :=
  ∀ RS RL : ℝ, 4 * RS * RL ≤ (RS + RL) ^ 2

theorem target_lemma : lem_b67_jacobi_power_sq_spec := by
  intro r s
  nlinarith only [sq_nonneg (r-s)]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
