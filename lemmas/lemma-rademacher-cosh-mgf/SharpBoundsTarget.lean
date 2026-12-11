import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Rademacher Hyperbolic Cosine Sub-Gaussian MGF Bound (`lemma-rademacher-cosh-mgf`): Standalone sub-Gaussian MGF inequality proving a symmetric ±1 Rademacher variable has variance proxy 1. -/
def lemma_rademacher_cosh_mgf_spec : Prop :=
  ∀ x : ℝ, (Real.exp x + Real.exp (-x)) / 2 ≤ Real.exp ((x ^ 2) / 2)

theorem target_lemma : lemma_rademacher_cosh_mgf_spec := by
  intro x
  simpa only [Real.cosh_eq] using Real.cosh_le_exp_half_sq x

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
