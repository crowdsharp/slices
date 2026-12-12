import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith


namespace CrowdSharp.Lemmas

/-- Cosine Quadratic Lower Bound: 1 - cos θ ≤ θ²/2 -/
noncomputable def lem_b62_pendulum_cos_quad_spec : Prop :=
  ∀ θ : ℝ, 1 - Real.cos θ ≤ θ ^ 2 / 2

theorem target_lemma : lem_b62_pendulum_cos_quad_spec := by
  intro θ
  linarith only [Real.one_sub_sq_div_two_le_cos (x:=θ)]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
