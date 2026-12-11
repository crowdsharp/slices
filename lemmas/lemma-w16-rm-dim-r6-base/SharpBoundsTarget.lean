/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w16_rm_dim_r6_base/ -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Choose.Sum

namespace CrowdSharp.Lemmas

/-- dim RM(6,6) = 2^6 -/
noncomputable def lemma_w16_rm_dim_r6_base_spec : Prop :=
  ∑ i ∈ Finset.range (6 + 1), ((Nat.choose 6 i) : ℝ) = (2 : ℝ) ^ 6

theorem target_lemma : lemma_w16_rm_dim_r6_base_spec := by
  unfold lemma_w16_rm_dim_r6_base_spec
  exact_mod_cast Nat.sum_range_choose 6

#print axioms target_lemma

end CrowdSharp.Lemmas
