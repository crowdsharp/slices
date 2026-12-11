/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/me/b140-mertens-abs-n170/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace SharpBounds

/-- Mertens Function |M(170)| Upper Bound (N = 170). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  (|(∑ n ∈ Finset.Icc 1 170, (ArithmeticFunction.moebius n : ℤ))| : ℝ) ≤ C

private theorem split_mertens (a b : ℕ) (h : a ≤ b) :
    (∑ n ∈ Finset.Icc 1 b, ArithmeticFunction.moebius n) =
      (∑ n ∈ Finset.Icc 1 a, ArithmeticFunction.moebius n) +
      (∑ n ∈ Finset.Icc (a + 1) b, ArithmeticFunction.moebius n) := by
  have hleft : (Finset.Icc 1 b).filter (fun n => n ≤ a) = Finset.Icc 1 a := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  have hright : (Finset.Icc 1 b).filter (fun n => ¬ n ≤ a) = Finset.Icc (a + 1) b := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  rw [← hleft, ← hright, Finset.sum_filter_add_sum_filter_not]

set_option maxRecDepth 4096 in
theorem target_bound : target_pred 2 := by
  unfold target_pred
  have h0 : (∑ k ∈ Finset.Icc 1 40, ArithmeticFunction.moebius k) = 0 := by
    decide +kernel
  have h1 : (∑ k ∈ Finset.Icc 41 80, ArithmeticFunction.moebius k) = (-4) := by
    decide +kernel
  have h2 : (∑ k ∈ Finset.Icc 81 120, ArithmeticFunction.moebius k) = 1 := by
    decide +kernel
  have h3 : (∑ k ∈ Finset.Icc 121 160, ArithmeticFunction.moebius k) = 3 := by
    decide +kernel
  have h4 : (∑ k ∈ Finset.Icc 161 170, ArithmeticFunction.moebius k) = (-2) := by
    decide +kernel
  rw [← Int.cast_sum, split_mertens 160 170 (by decide),
    split_mertens 120 160 (by decide),
    split_mertens 80 120 (by decide),
    split_mertens 40 80 (by decide),
    h0,
    h1,
    h2,
    h3,
    h4]
  norm_num

#print axioms target_bound

end SharpBounds
