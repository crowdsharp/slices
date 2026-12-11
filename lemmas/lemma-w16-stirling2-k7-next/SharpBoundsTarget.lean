/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w16_stirling2_k7_next/ -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- S(8,7) = C(8,2) -/
noncomputable def lemma_w16_stirling2_k7_next_spec : Prop :=
  (1 : ℝ) / ((Nat.factorial 7) : ℝ) * ∑ j ∈ Finset.range (7 + 1), ((-1 : ℝ) ^ (7 - j)) * ((Nat.choose 7 j) : ℝ) * ((j : ℝ) ^ 8) = ((Nat.choose (7+1) 2) : ℝ)

theorem target_lemma : lemma_w16_stirling2_k7_next_spec := by
  unfold lemma_w16_stirling2_k7_next_spec
  norm_num [Finset.sum_range_succ, Nat.factorial, Nat.choose]

#print axioms target_lemma

end CrowdSharp.Lemmas
