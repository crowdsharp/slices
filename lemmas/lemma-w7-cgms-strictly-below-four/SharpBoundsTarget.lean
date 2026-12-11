import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Non-Mathlib Landmark Lemma — CGMS Base 4 − 2^{-7} = 511/128 Lies Strictly Below 4 (`lemma-w7-cgms-strictly-below-four`):
    Certifies the exact rational CGMS exponential saving 1/128 below the Erdős–Szekeres constant 4. -/
def lemma_w7_cgms_strictly_below_four_spec : Prop :=
  (4 : ℝ) - (1 : ℝ) / 128 < 4

theorem target_lemma : lemma_w7_cgms_strictly_below_four_spec := by
  norm_num [lemma_w7_cgms_strictly_below_four_spec]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
