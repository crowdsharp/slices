import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

namespace CrowdSharp.Lemmas

/-- Rademacher Sub-Gaussian Lemma: cosh(t) ≤ exp(t²/2) -/
noncomputable def lem_b60_rademacher_cosh_exp_spec : Prop :=
  ∀ t : ℝ, Real.cosh t ≤ Real.exp (t ^ 2 / 2)

theorem target_lemma : lem_b60_rademacher_cosh_exp_spec := by
  exact Real.cosh_le_exp_half_sq

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
