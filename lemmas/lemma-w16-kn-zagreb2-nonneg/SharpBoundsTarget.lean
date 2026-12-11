/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w16_kn_zagreb2_nonneg/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace CrowdSharp.Lemmas

/-- Complete Graph K_n Second Zagreb Index M₂(K_n) ≥ 0 -/
noncomputable def lemma_w16_kn_zagreb2_nonneg_spec : Prop :=
  ∀ n : ℕ, 3 ≤ n → 0 ≤ ((n : ℝ) * (((n : ℝ) - 1) ^ 3) / 2)

private theorem index_ge_twelve (n : ℕ) (hn : 3 ≤ n) :
    (12 : ℝ) ≤ (n : ℝ) * ((n : ℝ) - 1) ^ 3 / 2 := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : (2 : ℝ) ^ 3 ≤ ((n : ℝ) - 1) ^ 3 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) 3
  have hm := mul_le_mul hn' hp (by norm_num : (0 : ℝ) ≤ 2 ^ 3) (by linarith : (0 : ℝ) ≤ n)
  linarith
theorem target_lemma : lemma_w16_kn_zagreb2_nonneg_spec := by
  intro n hn
  exact le_trans (by norm_num : (0 : ℝ) ≤ 12) (index_ge_twelve n hn)

#print axioms target_lemma

end CrowdSharp.Lemmas
