/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w16_pn_forgotten_next/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- Path Graph P_n Forgotten Index F(P_n) n=4 -/
noncomputable def lemma_w16_pn_forgotten_next_spec : Prop :=
  (8 * (4 : ℝ) - 14) = (18 : ℝ)

theorem target_lemma : lemma_w16_pn_forgotten_next_spec := by
  norm_num [lemma_w16_pn_forgotten_next_spec]

#print axioms target_lemma

end CrowdSharp.Lemmas
