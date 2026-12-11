/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w6_mertens_trivial_bound/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- Trivial Mertens Linear Bound |M(N)| ≤ N. -/
noncomputable def lemma_w6_mertens_trivial_bound_spec : Prop :=
  ∀ N : ℕ, |(∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius n : ℤ))| ≤ (N : ℤ)

theorem target_lemma : lemma_w6_mertens_trivial_bound_spec := by
  intro N
  calc
    _ ≤ ∑ n ∈ Finset.Icc 1 N, |(ArithmeticFunction.moebius n : ℤ)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ Finset.Icc 1 N, (1 : ℤ) :=
      Finset.sum_le_sum fun _ _ => ArithmeticFunction.abs_moebius_le_one
    _ = N := by simp [Nat.card_Icc]

#print axioms target_lemma

end CrowdSharp.Lemmas
