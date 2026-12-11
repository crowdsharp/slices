/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w13_hockey_col6_base/ -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Choose.Sum

namespace CrowdSharp.Lemmas

/-- Hockey-Stick Col 6 Base n=6 -/
noncomputable def lemma_w13_hockey_col6_base_spec : Prop :=
  ∑ k ∈ Finset.Icc 6 6, ((Nat.choose k 6) : ℝ) = 1

private theorem column_sum (n : ℕ) :
    (∑ k ∈ Finset.Icc 6 n, ((Nat.choose k 6) : ℝ)) = ((Nat.choose (n + 1) 7) : ℝ) := by
  exact_mod_cast Nat.sum_Icc_choose n 6
theorem target_lemma : lemma_w13_hockey_col6_base_spec := by
  unfold lemma_w13_hockey_col6_base_spec
  rw [column_sum]
  norm_num

#print axioms target_lemma

end CrowdSharp.Lemmas
