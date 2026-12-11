import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

namespace CrowdSharp.Lemmas

/-- Cantelli Quadratic Optimization: min_{λ > 0} (v + λ²)/(t + λ)² = v/(v + t²) -/
noncomputable def lem_b60_cantelli_quadratic_opt_spec : Prop :=
  ∀ v t lam : ℝ, 0 ≤ v → 0 < t → 0 < lam →
    v / (v + t ^ 2) ≤ (v + lam ^ 2) / (t + lam) ^ 2

theorem target_lemma : lem_b60_cantelli_quadratic_opt_spec := by
  intro v t lam hv ht hl
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  nlinarith only [sq_nonneg (v - lam*t)]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
