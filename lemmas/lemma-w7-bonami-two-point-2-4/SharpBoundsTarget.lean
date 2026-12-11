import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Non-Mathlib Landmark Lemma — Exact 1-Bit (2, 4) Bonami Inequality at ρ = 1/√3 (`lemma-w7-bonami-two-point-2-4`):
    Certifies the algebraic 1-bit base case of (2, 4)-hypercontractivity with exact deficit (8/9) b⁴ ≥ 0. -/
def lemma_w7_bonami_two_point_2_4_spec : Prop :=
  ∀ (a b : ℝ), a ^ 4 + 2 * a ^ 2 * b ^ 2 + b ^ 4 / 9 ≤ (a ^ 2 + b ^ 2) ^ 2

theorem target_lemma : lemma_w7_bonami_two_point_2_4_spec := by
  intro a b
  nlinarith only [sq_nonneg (b ^ 2)]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
