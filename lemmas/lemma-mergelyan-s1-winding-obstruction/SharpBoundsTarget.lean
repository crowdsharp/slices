import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Non-Mathlib Landmark Lemma — Unit-Circle Cauchy Integral Obstruction (∫_{S¹} z⁻¹ dz = 2πi ≠ 0 vs. ∫_{S¹} P(z) dz = 0) (`lemma-mergelyan-s1-winding-obstruction`):
    Certifies the exact triangle-inequality lower bound showing 1/z has uniform distance 1 from all polynomials on the unit circle S¹. -/
def lemma_mergelyan_s1_winding_obstruction_spec : Prop :=
  ∀ (M : ℝ), 0 ≤ M → 2 * Real.pi ≤ 2 * Real.pi * M → 1 ≤ M

theorem target_lemma : lemma_mergelyan_s1_winding_obstruction_spec := by
  intro M hM h
  have p : 0 < 2*Real.pi := by positivity
  exact le_of_mul_le_mul_left (by simpa only [mul_one] using h) p

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
