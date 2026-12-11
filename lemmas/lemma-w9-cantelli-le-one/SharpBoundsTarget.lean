/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w9_cantelli_le_one/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

namespace CrowdSharp.Lemmas

/-- Cantelli Tail Bound Sub-Unit 1/(1 + λ²) ≤ 1. -/
noncomputable def lemma_w9_cantelli_le_one_spec : Prop :=
  ∀ x : ℝ, (1 : ℝ) / (1 + x ^ 2) ≤ 1

theorem target_lemma : lemma_w9_cantelli_le_one_spec := by
  intro x
  apply (div_le_iff₀ (by positivity)).2
  linarith only [sq_nonneg x]

#print axioms target_lemma

end CrowdSharp.Lemmas
