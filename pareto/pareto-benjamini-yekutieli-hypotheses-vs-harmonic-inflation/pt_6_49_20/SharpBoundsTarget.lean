/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ...
   Submit Proof:     POST /api/pareto/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pareto/pareto-benjamini-yekutieli-hypotheses-vs-harmonic-inflation/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification — Tested Hypotheses m vs. Benjamini–Yekutieli Arbitrary-Dependence Harmonic Penalty H_m = ∑_{k=1}^m 1/k (`pareto-benjamini-yekutieli-hypotheses-vs-harmonic-inflation`):
    2D hypothesis count m vs. exact Benjamini–Yekutieli harmonic factor H_m across 1 ≤ m ≤ 6. -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  1 ≤ x ∧ 1 ≤ y ∧
  ∃ m : ℕ, 1 ≤ m ∧ m ≤ 6 ∧
    x ≤ (m : ℝ) ∧
    (∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / (k : ℝ)) ≤ y

theorem target_point : pareto_pred 6 (49/20) := by
  refine ⟨by norm_num,by norm_num,6,by decide,by decide,by norm_num,?_⟩
  rw [show (Finset.Icc 1 6 : Finset ℕ) = (Finset.range 7).erase 0 by decide]
  rw [Finset.sum_erase_eq_sub (by decide : 0 ∈ Finset.range 7)]
  norm_num [Finset.sum_range_succ]

#print axioms target_point

end CrowdSharp.Pareto
