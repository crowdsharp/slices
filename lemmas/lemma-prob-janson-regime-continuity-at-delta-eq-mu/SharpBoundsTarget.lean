import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Janson Two-Regime Exponent Continuity at Crossover Δ = μ: μ − Δ/2 = μ/2 = μ² / (2 Δ)
CrowdSharp Structural Lemma `lemma-prob-janson-regime-continuity-at-delta-eq-mu` (Probabilistic Combinatorics & Percolation — `summit-martingale-correlation`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-prob-janson-regime-continuity-at-delta-eq-mu`. -/
def prob_janson_regime_continuity_at_delta_eq_mu : Prop :=
  ∀ μ : ℝ, μ ≠ 0 → μ - μ / 2 = (μ ^ 2) / (2 * μ)

theorem target_lemma : prob_janson_regime_continuity_at_delta_eq_mu := by
  intro μ hμ
  field_simp [hμ]
  <;> ring

#print axioms target_lemma
end CrowdSharp.Lemmas
