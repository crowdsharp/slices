/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w16_knn_hyperwiener_ge_base/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace CrowdSharp.Lemmas

/-- Complete Bipartite K_{n,n} Hyper-Wiener WW(K_{n,n}) Lower Bound -/
noncomputable def lemma_w16_knn_hyperwiener_ge_base_spec : Prop :=
  ∀ n : ℕ, 2 ≤ n → (10 : ℝ) ≤ (4 * ((n : ℝ) ^ 2) - 3 * (n : ℝ))

theorem target_lemma : lemma_w16_knn_hyperwiener_ge_base_spec := by
  intro n hn
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h := mul_nonneg (sub_nonneg.mpr hn') (show 0 ≤ 4 * (n : ℝ) + 5 by linarith)
  nlinarith

#print axioms target_lemma

end CrowdSharp.Lemmas
