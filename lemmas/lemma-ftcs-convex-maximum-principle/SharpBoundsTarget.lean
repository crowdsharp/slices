import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- 1D Explicit FTCS Diffusion Discrete Maximum Principle (0 ≤ r ≤ 1/2) (`lemma-ftcs-convex-maximum-principle`): Standalone 3-point stencil maximum-principle lemma proving explicit diffusion is L^∞-nonexpansive whenever 0 ≤ r ≤ 1/2. -/
def lemma_ftcs_convex_maximum_principle_spec : Prop :=
  ∀ (r uL uC uR B : ℝ),
    0 ≤ r → r ≤ (1 / 2 : ℝ) → |uL| ≤ B → |uC| ≤ B → |uR| ≤ B →
    |(1 - 2 * r) * uC + r * uL + r * uR| ≤ B

theorem target_lemma : lemma_ftcs_convex_maximum_principle_spec := by
  intro r l c t B hr hr1 hl hc ht
  have hc0 : 0≤1-2*r := by linarith
  apply abs_le.mpr
  constructor
  · linarith only [mul_le_mul_of_nonneg_left (abs_le.mp hl).1 hr, mul_le_mul_of_nonneg_left (abs_le.mp hc).1 hc0, mul_le_mul_of_nonneg_left (abs_le.mp ht).1 hr]
  · linarith only [mul_le_mul_of_nonneg_left (abs_le.mp hl).2 hr, mul_le_mul_of_nonneg_left (abs_le.mp hc).2 hc0, mul_le_mul_of_nonneg_left (abs_le.mp ht).2 hr]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
