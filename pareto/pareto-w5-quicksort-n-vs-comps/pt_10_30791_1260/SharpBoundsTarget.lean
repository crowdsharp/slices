/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ...
   Submit Proof:     POST /api/pareto/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pareto/spec_pareto_w5_quicksort_n_vs_comps/ -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Elements n vs. Randomized Quicksort Expected Comparisons -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  6 ≤ x ∧ 10 ≤ y ∧ ∃ n ∈ ({6, 10, 16} : Finset ℕ), x ≤ (n : ℝ) ∧ 2 * ((n : ℝ) + 1) * (∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ)) - 4 * (n : ℝ) ≤ y

private theorem harmonic_step (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 (n + 1), (1 : ℝ) / (k : ℝ)) =
      (1 : ℝ) / ((n + 1 : ℕ) : ℝ) + ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) := by
  have hset : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : n + 1 ∉ Finset.Icc 1 n := by
    intro h
    have := (Finset.mem_Icc.mp h).2
    omega
  rw [hset, Finset.sum_insert hnot]

private theorem harmonic_zero : (∑ k ∈ Finset.Icc (1 : ℕ) 0, (1 : ℝ) / (k : ℝ)) = 0 := by
  rw [show Finset.Icc (1 : ℕ) 0 = ∅ from by decide, Finset.sum_empty]

theorem target_point : pareto_pred 10 (30791 / 1260) := by
  refine ⟨by norm_num, by norm_num, 10, by decide, by norm_num, ?_⟩
  rw [harmonic_step 9, harmonic_step 8, harmonic_step 7, harmonic_step 6, harmonic_step 5,
    harmonic_step 4, harmonic_step 3, harmonic_step 2, harmonic_step 1, harmonic_step 0,
    harmonic_zero]
  norm_num

#print axioms target_point

end CrowdSharp.Pareto
