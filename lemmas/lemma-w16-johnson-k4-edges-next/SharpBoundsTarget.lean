/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w16_johnson_k4_edges_next/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Choose.Basic

namespace CrowdSharp.Lemmas

/-- Johnson Graph J(n, 4) Edge Count n=6 -/
noncomputable def lemma_w16_johnson_k4_edges_next_spec : Prop :=
  (2 * ((6 : ℝ) - 4) * ((Nat.choose 6 4) : ℝ)) = (60 : ℝ)

theorem target_lemma : lemma_w16_johnson_k4_edges_next_spec := by
  unfold lemma_w16_johnson_k4_edges_next_spec
  rw [show Nat.choose 6 4 = 15 from rfl]
  norm_num

#print axioms target_lemma

end CrowdSharp.Lemmas
