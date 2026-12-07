/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit OR PR to https://github.com/crowdsharp/slices under slices/lemmas/bridge-andrica-prime-gap/ -/

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace CrowdSharp.Lemmas

/-- Exact algebraic equivalence between Andrica's inequality and p_{n+1} - p_n < 2√p_n + 1 for real x, y ≥ 0. -/
def bridge_andrica_equiv_spec : Prop :=
  ∀ (x y : ℝ), 0 ≤ x → x ≤ y →
    (Real.sqrt y - Real.sqrt x < 1 ↔ y - x < 2 * Real.sqrt x + 1)

theorem target_lemma : bridge_andrica_equiv_spec := by
  intro x y hx hxy
  have hy := hx.trans hxy
  have hsx := Real.sq_sqrt hx
  have hsy := Real.sq_sqrt hy
  have hpos : 0 < Real.sqrt x + 1 + Real.sqrt y := by positivity
  constructor
  · intro h
    nlinarith [mul_pos (show 0 < Real.sqrt x + 1 - Real.sqrt y by linarith) hpos]
  · intro h
    by_contra! hn
    nlinarith [mul_nonneg (show 0 ≤ Real.sqrt y - (Real.sqrt x + 1) by linarith) hpos.le]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
