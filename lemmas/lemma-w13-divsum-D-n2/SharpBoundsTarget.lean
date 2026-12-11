/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w13_divsum_D_n2/ -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace CrowdSharp.Lemmas

/-- D(2) = 3 -/
noncomputable def lemma_w13_divsum_D_n2_spec : Prop :=
  ∑ k ∈ Finset.Icc 1 2, ((Nat.divisors k).card : ℝ) = 3

theorem target_lemma : lemma_w13_divsum_D_n2_spec := by
  unfold lemma_w13_divsum_D_n2_spec
  have h : (∑ k ∈ Finset.Icc 1 2, (Nat.divisors k).card) = 3 := by
    decide
  rw [← Nat.cast_sum, h] <;> norm_num

#print axioms target_lemma

end CrowdSharp.Lemmas
