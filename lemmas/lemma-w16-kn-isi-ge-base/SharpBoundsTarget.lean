/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w16_kn_isi_ge_base/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace CrowdSharp.Lemmas

/-- Complete Graph K_n Inverse Sum Indeg ISI(K_n) Lower Bound -/
noncomputable def lemma_w16_kn_isi_ge_base_spec : Prop :=
  ∀ n : ℕ, 3 ≤ n → (3.0 : ℝ) ≤ ((n : ℝ) * (((n : ℝ) - 1) ^ 2) / 4)

private theorem isi_formula_ge_three (n : ℕ) (hn : 3 ≤ n) :
    (3 : ℝ) ≤ (n : ℝ) * ((n : ℝ) - 1) ^ 2 / 4 := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : (2 : ℝ) ^ 2 ≤ ((n : ℝ) - 1) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) 2
  have hprod := mul_le_mul hn' hp (by norm_num : (0 : ℝ) ≤ 2 ^ 2) (by linarith : (0 : ℝ) ≤ n)
  linarith
theorem target_lemma : lemma_w16_kn_isi_ge_base_spec := by
  intro n hn
  have h := isi_formula_ge_three n hn
  norm_num at *
  exact h

#print axioms target_lemma

end CrowdSharp.Lemmas
