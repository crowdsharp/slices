/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w13_helm_zagreb1_base/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- Helm Graph H_n First Zagreb Index M₁(H_n) Base n=3 -/
noncomputable def lemma_w13_helm_zagreb1_base_spec : Prop :=
  ((3 : ℝ) ^ 2 + 17 * (3 : ℝ)) = (60 : ℝ)

theorem target_lemma : lemma_w13_helm_zagreb1_base_spec := by
  norm_num [lemma_w13_helm_zagreb1_base_spec]

#print axioms target_lemma

end CrowdSharp.Lemmas
