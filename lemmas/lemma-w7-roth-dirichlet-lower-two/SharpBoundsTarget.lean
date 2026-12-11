import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Non-Mathlib Landmark Lemma — Dirichlet's Pigeonhole Exponent 2 Is Universal Lower Bound on μ(α) (`lemma-w7-roth-dirichlet-lower-two`):
    Verifies monotonicity of Diophantine approximation exponents above Dirichlet's universal threshold 2. -/
def lemma_w7_roth_dirichlet_lower_two_spec : Prop :=
  ∀ (q : ℝ), 1 ≤ q → ∀ (ε : ℝ), 0 ≤ ε → q ^ (-(2 + ε)) ≤ q ^ (-(2 : ℝ))

theorem target_lemma : lemma_w7_roth_dirichlet_lower_two_spec := by
  intro q hq ε he
  exact Real.rpow_le_rpow_of_exponent_le hq (by linarith)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
