/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w13_hypercube_forgotten_base/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- Hypercube Q_d Forgotten Index F(Q_d) Base n=2 -/
noncomputable def lemma_w13_hypercube_forgotten_base_spec : Prop :=
  (((2 : ℝ) ^ 3) * ((2 : ℝ) ^ 2)) = (32 : ℝ)

theorem target_lemma : lemma_w13_hypercube_forgotten_base_spec := by
  norm_num [lemma_w13_hypercube_forgotten_base_spec]

#print axioms target_lemma

end CrowdSharp.Lemmas
