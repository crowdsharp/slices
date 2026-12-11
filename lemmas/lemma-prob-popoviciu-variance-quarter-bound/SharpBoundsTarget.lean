/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.prob_popoviciu_variance_quarter_bound : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : prob_popoviciu_variance_quarter_bound := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-prob-popoviciu-variance-quarter-bound`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-prob-popoviciu-variance-quarter-bound/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Popoviciu–Hoeffding [0, 1] Variance Ceiling: ∀ p ∈ [0, 1], p(1 − p) ≤ 1/4 (Yielding CGF Factor (1/2)(1/4) = 1/8!)
CrowdSharp Structural Lemma `lemma-prob-popoviciu-variance-quarter-bound` (Probabilistic Combinatorics & Percolation — `summit-hoeffding-pinsker-concentration`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-prob-popoviciu-variance-quarter-bound`. -/
def prob_popoviciu_variance_quarter_bound : Prop :=
  (∀ p : ℝ, p * (1 - p) ≤ (1 : ℝ) / 4) ∧ ((1 : ℝ) / 2) * (1 / 4) = 1 / 8

theorem target_lemma : prob_popoviciu_variance_quarter_bound := by
  constructor
  · intro p
    nlinarith only [sq_nonneg (p - 1/2)]
  · norm_num

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
