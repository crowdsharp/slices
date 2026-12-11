/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lem_b63_pigou_smoothness_ineq/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace CrowdSharp.Lemmas

/-- Roughgarden–Tardos (1, 1/4)-Smoothness Lemma: x y ≤ x² + (1/4) y² -/
noncomputable def lem_b63_pigou_smoothness_ineq_spec : Prop :=
  ∀ x y : ℝ, x * y ≤ x ^ 2 + (1 : ℝ) / 4 * y ^ 2

theorem target_lemma : lem_b63_pigou_smoothness_ineq_spec := by
  intro x y
  nlinarith only [sq_nonneg (x - y / 2)]

#print axioms target_lemma

end CrowdSharp.Lemmas
