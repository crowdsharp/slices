/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w8_mobius_gt_prism/ -/

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- Möbius Ladder Exceeds Prism Spanning Trees τ(M_{2n}) > τ(Y_n). -/
noncomputable def lemma_w8_mobius_gt_prism_spec : Prop :=
  ∀ n : ℕ, 1 ≤ n → ((n : ℝ) / 2) * ((2 + Real.sqrt 3) ^ n + (2 - Real.sqrt 3) ^ n - 2) < ((n : ℝ) / 2) * ((2 + Real.sqrt 3) ^ n + (2 - Real.sqrt 3) ^ n + 2)

theorem target_lemma : lemma_w8_mobius_gt_prism_spec := by
  intro n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  exact mul_lt_mul_of_pos_left (by linarith) (div_pos hn' (by norm_num))

#print axioms target_lemma

end CrowdSharp.Lemmas
