/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w10_mercator_first_pair/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- Mercator First Pair Identity 1 - 1/2 = 1/2. -/
noncomputable def lemma_w10_mercator_first_pair_spec : Prop :=
  (1 : ℝ) - 1 / 2 = 1 / 2

theorem target_lemma : lemma_w10_mercator_first_pair_spec := by
  norm_num [lemma_w10_mercator_first_pair_spec]

#print axioms target_lemma

end CrowdSharp.Lemmas
