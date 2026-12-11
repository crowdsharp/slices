/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ...
   Submit Proof:     POST /api/pareto/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pareto/spec_pareto_w16_pent_pyramidal_n_vs_sum/ -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Scale n vs. Cumulative Pentagonal Pyramidal Numbers PP₅(n) -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  (2 : ℝ) ≤ x ∧ (7 : ℝ) ≤ y ∧ ∃ n ∈ ({2, 5, 10} : Finset ℕ), x ≤ (n : ℝ) ∧ (∑ k ∈ Finset.Icc 1 n, (((k : ℝ) ^ 2) * ((k : ℝ) + 1) / 2)) ≤ y

private theorem pentagonal_pyramidal_sum (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, ((k : ℝ) ^ 2 * ((k : ℝ) + 1) / 2)) =
      (n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 2) * (3 * (n : ℝ) + 1) / 24 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hs : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hn : n + 1 ∉ Finset.Icc 1 n := by simp
    rw [hs, Finset.sum_insert hn, ih]
    push_cast
    ring
theorem target_point : pareto_pred 10 1705 := by
  unfold pareto_pred
  refine ⟨by norm_num, by norm_num, 10, by simp, by norm_num, ?_⟩
  rw [pentagonal_pyramidal_sum]
  norm_num

#print axioms target_point

end CrowdSharp.Pareto
