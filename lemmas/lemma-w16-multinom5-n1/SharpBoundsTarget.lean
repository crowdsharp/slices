/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w16_multinom5_n1/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- 5-Multinomial n=1 -/
noncomputable def lemma_w16_multinom5_n1_spec : Prop :=
  ((Nat.factorial 5) : ℝ) / (((Nat.factorial 1) : ℝ) ^ 5) = ((Nat.factorial 5) : ℝ)

theorem target_lemma : lemma_w16_multinom5_n1_spec := by
  norm_num [lemma_w16_multinom5_n1_spec, Nat.factorial]

#print axioms target_lemma

end CrowdSharp.Lemmas
