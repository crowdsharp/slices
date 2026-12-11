/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w7_binary_entropy_half/ -/

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- Binary Entropy Maximum at p = 1/2: H₂(1/2) = 1. -/
noncomputable def lemma_w7_binary_entropy_half_spec : Prop :=
  -((1 / 2 : ℝ) * (Real.log (1 / 2) / Real.log 2) + (1 - 1 / 2) * (Real.log (1 - 1 / 2) / Real.log 2)) = 1

theorem target_lemma : lemma_w7_binary_entropy_half_spec := by
  unfold lemma_w7_binary_entropy_half_spec
  have hpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num,
    Real.log_div (by norm_num : (1 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0),
    Real.log_one, zero_sub, neg_div, div_self hpos.ne']
  norm_num

#print axioms target_lemma

end CrowdSharp.Lemmas
