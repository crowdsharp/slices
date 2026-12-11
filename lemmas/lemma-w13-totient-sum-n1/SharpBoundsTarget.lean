/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w13_totient_sum_n1/ -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Totient
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace CrowdSharp.Lemmas

/-- Φ(1) = 1 -/
noncomputable def lemma_w13_totient_sum_n1_spec : Prop :=
  ∑ k ∈ Finset.Icc 1 1, ((Nat.totient k) : ℝ) = 1

theorem target_lemma : lemma_w13_totient_sum_n1_spec := by
  unfold lemma_w13_totient_sum_n1_spec
  have h : (∑ k ∈ Finset.Icc 1 1, Nat.totient k) = 1 := by
    decide
  rw [← Nat.cast_sum, h] <;> norm_num

#print axioms target_lemma

end CrowdSharp.Lemmas
