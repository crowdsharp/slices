/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w16_stirling2_k6_next/ -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- S(7,6) = C(7,2) -/
noncomputable def lemma_w16_stirling2_k6_next_spec : Prop :=
  (1 : ℝ) / ((Nat.factorial 6) : ℝ) * ∑ j ∈ Finset.range (6 + 1), ((-1 : ℝ) ^ (6 - j)) * ((Nat.choose 6 j) : ℝ) * ((j : ℝ) ^ 7) = ((Nat.choose (6+1) 2) : ℝ)

theorem target_lemma : lemma_w16_stirling2_k6_next_spec := by
  unfold lemma_w16_stirling2_k6_next_spec
  norm_num [Finset.sum_range_succ, Nat.factorial, Nat.choose]

#print axioms target_lemma

end CrowdSharp.Lemmas
