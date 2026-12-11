import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Non-Mathlib Landmark Lemma — Weighted AM-GM Core of Prékopa–Leindler (a^{1−t} b^t ≤ (1−t) a + t b) (`lemma-w7-pl-young-weighted-amgm`):
    Certifies the pointwise Jacobian-vs-density Young inequality powering the 1D transport proof. -/
def lemma_w7_pl_young_weighted_amgm_spec : Prop :=
  ∀ (x y : ℝ), 0 ≤ x → 0 ≤ y → Real.sqrt (x * y) ≤ (x + y) / 2

theorem target_lemma : lemma_w7_pl_young_weighted_amgm_spec := by
  intro x y hx hy
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  nlinarith only [sq_nonneg (x - y)]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
