/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w13_prism_zagreb2_pos/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace CrowdSharp.Lemmas

/-- Prism Graph Y_n Second Zagreb Index M₂(Y_n) Positivity -/
noncomputable def lemma_w13_prism_zagreb2_pos_spec : Prop :=
  ∀ n : ℕ, 3 ≤ n → 0 < (27 * (n : ℝ))

theorem target_lemma : lemma_w13_prism_zagreb2_pos_spec := by
  intro n hn
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

#print axioms target_lemma

end CrowdSharp.Lemmas
