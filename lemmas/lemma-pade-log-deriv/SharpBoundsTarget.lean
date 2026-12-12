import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


namespace CrowdSharp.Lemmas

/-- Padé Log Derivative Positivity: 1/(1+x) - 2/(2+x) + 2x/(2+x)² = x²/((1+x)(2+x)²) ≥ 0 -/
noncomputable def lemma_pade_log_deriv_spec : Prop :=
  ∀ x : ℝ, 0 ≤ x → 1 / (1 + x) - 4 / (2 + x) ^ 2 = x ^ 2 / ((1 + x) * (2 + x) ^ 2)

theorem target_lemma : lemma_pade_log_deriv_spec := by
  intro x hx
  have h1 : 0 < 1+x := by linarith
  have h2 : 0 < 2+x := by linarith
  field_simp [h1.ne',h2.ne'] <;> ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
