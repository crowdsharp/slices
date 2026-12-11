/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w13_fuss_cat_5_n1/ -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Choose.Basic

namespace CrowdSharp.Lemmas

/-- C^(5)_1 = 1 -/
noncomputable def lemma_w13_fuss_cat_5_n1_spec : Prop :=
  ((Nat.choose (5 * 1) 1) : ℝ) / ((4 * 1 + 1) : ℝ) = 1

theorem target_lemma : lemma_w13_fuss_cat_5_n1_spec := by
  norm_num [lemma_w13_fuss_cat_5_n1_spec, Nat.choose_one_right]

#print axioms target_lemma

end CrowdSharp.Lemmas
