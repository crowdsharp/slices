/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w9_catalan_term_pos/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity

namespace CrowdSharp.Lemmas

/-- Catalan Series Term Positivity 1/(2k+1)² > 0. -/
noncomputable def lemma_w9_catalan_term_pos_spec : Prop :=
  ∀ k : ℕ, 0 < (1 : ℝ) / ((2 * (k : ℝ) + 1) ^ 2)

theorem target_lemma : lemma_w9_catalan_term_pos_spec := by
  intro k
  positivity

#print axioms target_lemma

end CrowdSharp.Lemmas
