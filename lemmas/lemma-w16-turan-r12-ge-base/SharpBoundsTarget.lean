/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w16_turan_r12_ge_base/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace CrowdSharp.Lemmas

/-- Complete 12-Partite Turán Edges t_12(12n) Lower Bound -/
noncomputable def lemma_w16_turan_r12_ge_base_spec : Prop :=
  ∀ n : ℕ, 2 ≤ n → (264 : ℝ) ≤ ((66 : ℝ) * ((n : ℝ) ^ 2))

theorem target_lemma : lemma_w16_turan_r12_ge_base_spec := by
  intro n hn
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hn' 2
  norm_num at h
  linarith

#print axioms target_lemma

end CrowdSharp.Lemmas
