/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w13_book_zagreb1_ge_base/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace CrowdSharp.Lemmas

/-- Book Graph B_n First Zagreb Index M₁(B_n) Lower Bound -/
noncomputable def lemma_w13_book_zagreb1_ge_base_spec : Prop :=
  ∀ n : ℕ, 3 ≤ n → (56 : ℝ) ≤ (2 * (((n : ℝ) + 1) ^ 2) + 8 * (n : ℝ))

theorem target_lemma : lemma_w13_book_zagreb1_ge_base_spec := by
  intro n hn
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4)
    (show (4 : ℝ) ≤ (n : ℝ) + 1 by linarith) 2
  norm_num at h
  nlinarith

#print axioms target_lemma

end CrowdSharp.Lemmas
