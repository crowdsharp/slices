import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Non-Mathlib Landmark Lemma — Ramanujan Bound 2√(d − 1) Is Strictly Less Than d for Every d ≥ 3 (`lemma-w7-mss-ramanujan-strictly-below-d`):
    Certifies the spectral gap d − 2√(d − 1) > 0 for every degree d ≥ 3. -/
def lemma_w7_mss_ramanujan_strictly_below_d_spec : Prop :=
  ∀ (d : ℝ), 3 ≤ d → 4 * (d - 1) < d ^ 2

theorem target_lemma : lemma_w7_mss_ramanujan_strictly_below_d_spec := by
  intro d hd
  nlinarith only [sq_nonneg (d - 3), hd]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
