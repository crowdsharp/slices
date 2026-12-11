/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w16_beta4_alt_n2/ -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace CrowdSharp.Lemmas

/-- β_4(2) = 1 - 3^-4 -/
noncomputable def lemma_w16_beta4_alt_n2_spec : Prop :=
  ∑ k ∈ Finset.range 2, ((-1 : ℝ) ^ k) / (((2 * k + 1) : ℝ) ^ 4) = 1 - (1 : ℝ) / ((3 : ℝ) ^ 4)

theorem target_lemma : lemma_w16_beta4_alt_n2_spec := by
  norm_num [lemma_w16_beta4_alt_n2_spec, Finset.sum_range_succ]

#print axioms target_lemma

end CrowdSharp.Lemmas
