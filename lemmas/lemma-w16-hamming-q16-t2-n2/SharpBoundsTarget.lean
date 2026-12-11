/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w16_hamming_q16_t2_n2/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Choose.Basic

namespace CrowdSharp.Lemmas

/-- V_16(2,2) = 16^2 -/
noncomputable def lemma_w16_hamming_q16_t2_n2_spec : Prop :=
  1 + (15 : ℝ) * 2 + ((15 : ℝ) ^ 2) * ((Nat.choose 2 2) : ℝ) = (16 : ℝ) ^ 2

theorem target_lemma : lemma_w16_hamming_q16_t2_n2_spec := by
  norm_num [lemma_w16_hamming_q16_t2_n2_spec]

#print axioms target_lemma

end CrowdSharp.Lemmas
