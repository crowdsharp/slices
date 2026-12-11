import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- PL vs. L-Smoothness Compatibility Bound (μ ≤ L on Non-Constant Functions) (`lemma-pl-lsmooth-ratio-at-most-one`): Combining f(x) − f* ≥ ‖g‖₂²/(2L) from L-smoothness with ‖g‖₂² ≥ 2μ(f(x) − f*) forces μ ≤ L whenever f(x) > f*. -/
def lemma_pl_lsmooth_ratio_at_most_one_spec : Prop :=
  ∀ (μ L fx f_star g2 : ℝ),
    0 < μ → 0 < L → f_star < fx →
    2 * μ * (fx - f_star) ≤ g2 →
    f_star ≤ fx - g2 / (2 * L) →
    μ ≤ L

theorem target_lemma : lemma_pl_lsmooth_ratio_at_most_one_spec := by
  intro μ L f z g hμ hL hz hpl hdec
  have hd : g / (2*L) ≤ f-z := by linarith
  have hh := (div_le_iff₀ (by linarith : 0<2*L)).1 hd
  by_contra! bad
  nlinarith only [mul_pos (sub_pos.mpr bad) (sub_pos.mpr hz),hpl,hh]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
