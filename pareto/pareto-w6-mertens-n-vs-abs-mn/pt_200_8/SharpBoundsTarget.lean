/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ...
   Submit Proof:     POST /api/pareto/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pareto/spec_pareto_w6_mertens_n_vs_abs_mn/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Data.Finset.Insert
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Scale N vs. Mertens Function |M(N)| -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  50 ≤ x ∧ 1 ≤ y ∧ ∃ N ∈ ({50, 100, 200} : Finset ℕ), x ≤ (N : ℝ) ∧ (|(∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius n : ℤ))| : ℝ) ≤ y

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
theorem target_point : pareto_pred 200 8 := by
  unfold pareto_pred
  refine ⟨by norm_num, by norm_num, 200, by simp, by norm_num, ?_⟩
  have h0 : (∑ k ∈ Finset.Icc 1 40, ArithmeticFunction.moebius k) = 0 := by
    decide +kernel
  have h1 : (∑ k ∈ Finset.Icc 41 80, ArithmeticFunction.moebius k) = (-4) := by
    decide +kernel
  have h2 : (∑ k ∈ Finset.Icc 81 120, ArithmeticFunction.moebius k) = 1 := by
    decide +kernel
  have h3 : (∑ k ∈ Finset.Icc 121 160, ArithmeticFunction.moebius k) = 3 := by
    decide +kernel
  have h4 : (∑ k ∈ Finset.Icc 161 200, ArithmeticFunction.moebius k) = (-8) := by
    decide +kernel
  rw [← Int.cast_sum, split_mertens 160 200 (by decide),
    split_mertens 120 160 (by decide),
    split_mertens 80 120 (by decide),
    split_mertens 40 80 (by decide),
    h0,
    h1,
    h2,
    h3,
    h4]
  norm_num

#print axioms target_point

end CrowdSharp.Pareto
