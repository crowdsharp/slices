/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w13_rm_dim_r2_base/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity

namespace CrowdSharp.Lemmas

/-- dim RM(2, 2) = 2^2 -/
noncomputable def lemma_w13_rm_dim_r2_base_spec : Prop :=
  ∑ i ∈ Finset.range (2 + 1), ((Nat.choose 2 i) : ℝ) = (2 : ℝ) ^ 2

private theorem partial_choose (n : ℕ) :
    (∑ i ∈ Finset.range (2 + 1), ((Nat.choose n i) : ℝ)) =
      1 + (n : ℝ) + (Nat.choose n 2 : ℝ) := by
  simp [Finset.sum_range_succ]
theorem target_lemma : lemma_w13_rm_dim_r2_base_spec := by
  unfold lemma_w13_rm_dim_r2_base_spec
  rw [partial_choose]
  norm_num

#print axioms target_lemma

end CrowdSharp.Lemmas
