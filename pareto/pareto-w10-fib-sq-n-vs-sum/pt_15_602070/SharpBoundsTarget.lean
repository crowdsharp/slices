/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ...
   Submit Proof:     POST /api/pareto/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pareto/spec_pareto_w10_fib_sq_n_vs_sum/ -/

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Insert

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Index n vs. Fibonacci Sum of Squares ∑F_k² -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  5 ≤ x ∧ 1 ≤ y ∧ ∃ n ∈ ({5, 10, 15} : Finset ℕ), (n : ℝ) ≤ x ∧ y ≤ ((∑ k ∈ Finset.Icc 1 n, (Nat.fib k) ^ 2 : ℕ) : ℝ)

private theorem sum_fib_sq (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, (Nat.fib k) ^ 2) = Nat.fib n * Nat.fib (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Nat.fib_add_two (n := n)]
    ring

theorem target_point : pareto_pred 15 602070 := by
  unfold pareto_pred
  refine ⟨by norm_num, by norm_num, 15, by simp, by norm_num, ?_⟩
  rw [sum_fib_sq]
  norm_num

#print axioms target_point

end CrowdSharp.Pareto
