/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w13_hypercube_forgotten_nonneg/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace CrowdSharp.Lemmas

/-- Hypercube Q_d Forgotten Index F(Q_d) Nonnegativity -/
noncomputable def lemma_w13_hypercube_forgotten_nonneg_spec : Prop :=
  ∀ n : ℕ, 2 ≤ n → 0 ≤ (((n : ℝ) ^ 3) * ((2 : ℝ) ^ n))

theorem target_lemma : lemma_w13_hypercube_forgotten_nonneg_spec := by
  intro n hn
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hl := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hn' 3
  have hr := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn
  have hp := mul_le_mul hl hr (by norm_num : (0 : ℝ) ≤ 2 ^ 2)
    (pow_nonneg (by linarith : (0 : ℝ) ≤ n) 3)
  linarith

#print axioms target_lemma

end CrowdSharp.Lemmas
