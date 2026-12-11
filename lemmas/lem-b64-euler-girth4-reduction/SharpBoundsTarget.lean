import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace CrowdSharp.Lemmas

/-- Girth-4 Euler Reduction: V - E + F = 2 ∧ 4F ≤ 2E → E ≤ 2V - 4 -/
noncomputable def lem_b64_euler_girth4_reduction_spec : Prop :=
  ∀ V E F : ℝ, V - E + F = 2 → 4 * F ≤ 2 * E → E ≤ 2 * V - 4

theorem target_lemma : lem_b64_euler_girth4_reduction_spec := by
  intro V E F h1 h2
  linarith

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
