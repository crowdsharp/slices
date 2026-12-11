/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w9_s0_1072_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w9_s0_1072_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w9-s0-1072-gale-shapley-stable-matching`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w9-s0-1072-gale-shapley-stable-matching/ (exclude .lake/) -/

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Card

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-s0-1072-gale-shapley-stable-matching`) feeding `summit-gale-shapley-stable-matching` (Gale–Shapley Stable Matching Existence Theorem):
    Weighted Degree-Square Cauchy–Turán Deficit Lemma (Part Count r = 37, Multiplier m = 11) -/
def w9_s0_1072_spec : Prop :=
  ∀ (n : ℕ) (d : Fin n → ℝ),
    (∑ i : Fin n, ((37 : ℝ) * d i + (11 : ℝ))) ^ 2 ≤
      (n : ℝ) * (∑ i : Fin n, ((37 : ℝ) * d i + (11 : ℝ)) ^ 2)

theorem target_lemma : w9_s0_1072_spec := by
  intro n d
  simpa using Finset.sum_mul_sq_le_sq_mul_sq (R := ℝ) (Finset.univ : Finset (Fin n))
    (fun _ => 1) (fun i => 37 * d i + 11)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
