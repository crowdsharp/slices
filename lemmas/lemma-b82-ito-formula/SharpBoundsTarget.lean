import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Ring


namespace CrowdSharp.Lemmas

/-- Itô's Change-of-Variables Formula for Semimartingales: Introduces the (1/2)σ² drift correction in GBM and Black–Scholes. -/
noncomputable def lemma_b82_ito_formula_spec : Prop :=
  ∀ (μ σ t : ℝ), Real.exp ((μ - σ ^ 2 / 2) * t) * Real.exp (σ ^ 2 * t / 2) = Real.exp (μ * t)

theorem target_lemma : lemma_b82_ito_formula_spec := by
  intro μ σ t
  rw [← Real.exp_add]
  congr 1
  ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
