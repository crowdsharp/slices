/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ...
   Submit Proof:     POST /api/pareto/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pareto/pareto-condorcet-jury-size-vs-majority-accuracy/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification — Odd Jury Size n = 2m + 1 (at Competence p = 3/4) vs. Condorcet Majority Verdict Accuracy P_n(3/4) (`pareto-condorcet-jury-size-vs-majority-accuracy`):
    2D odd jury size 2m + 1 vs. exact p = 3/4 majority accuracy across m ∈ {0, 1, 2}. -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  1 ≤ x ∧ 0 < y ∧
  ∃ m : ℕ, m ≤ 3 ∧
    ((2 * m + 1 : ℕ) : ℝ) ≤ x ∧
    y ≤ ∑ k ∈ Finset.Icc (m + 1) (2 * m + 1),
      (Nat.choose (2 * m + 1) k : ℝ) * ((3 / 4 : ℝ) ^ k) * ((1 / 4 : ℝ) ^ ((2 * m + 1) - k))

theorem target_point : pareto_pred 7 (3807/4096) := by
  refine ⟨by norm_num,by norm_num,3,by decide,by norm_num,?_⟩
  rw [show (Finset.Icc (3+1) (2*3+1) : Finset ℕ) = {4,5,6,7} by decide]
  rw [Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_singleton]
  norm_num [Finset.sum_range_succ,Nat.choose]

#print axioms target_point

end CrowdSharp.Pareto
