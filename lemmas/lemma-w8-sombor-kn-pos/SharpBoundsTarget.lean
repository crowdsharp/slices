/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w8_sombor_kn_pos/ -/

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- Complete-Graph Sombor Index Positivity SO(K_n) > 0. -/
noncomputable def lemma_w8_sombor_kn_pos_spec : Prop :=
  ∀ n : ℕ, 2 ≤ n → 0 < (Real.sqrt 2 / 2) * ((n * (n - 1) ^ 2 : ℕ) : ℝ)

theorem target_lemma : lemma_w8_sombor_kn_pos_spec := by
  intro n h
  have hv : 0 < (n * (n - 1) ^ 2 : ℕ) := Nat.mul_pos (by omega) (pow_pos (by omega : 0 < n - 1) _)
  have hs : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  exact mul_pos (div_pos hs (by norm_num)) (by exact_mod_cast hv)

#print axioms target_lemma

end CrowdSharp.Lemmas
