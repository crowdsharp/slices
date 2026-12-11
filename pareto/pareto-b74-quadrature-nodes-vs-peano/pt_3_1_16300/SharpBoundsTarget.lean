/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ...
   Submit Proof:     POST /api/pareto/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pareto/spec_pareto_b74_quadrature_nodes_vs_peano/ -/

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Quadrature Node Count n vs. Peano Error Constant -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  1 ≤ x ∧ 0 < y ∧ ∃ (m : ℕ) (nodes weights : Fin m → ℝ), 1 ≤ m ∧ (m : ℝ) ≤ x ∧ ∀ k ≤ 2 * m, |((∫ t in (-1 : ℝ)..1, t ^ k) - ∑ i : Fin m, weights i * (nodes i) ^ k)| ≤ (Nat.factorial k : ℝ) * y

theorem target_point : pareto_pred 3 (1/16300) := by
  let r := Real.sqrt (301 / 500)
  have hr : r^2 = 301/500 := Real.sq_sqrt (by norm_num)
  let nodes : Fin 3 → ℝ := ![-r, 0, r]
  let weights : Fin 3 → ℝ := ![500/903, 806/903, 500/903]
  refine ⟨by norm_num, by norm_num, 3, nodes, weights, by decide, by norm_num, ?_⟩
  intro k hk
  have hk' : k ≤ 6 := hk
  have hsum :
      (∑ i : Fin 3, weights i * nodes i ^ k) =
        (500/903)*(-r)^k + (806/903)*(0:ℝ)^k + (500/903)*r^k := by
    simp [Fin.sum_univ_three, nodes, weights, add_assoc]
  rw [hsum, integral_pow]
  interval_cases k
  · norm_num [Nat.factorial]
  · ring_nf
    norm_num [Nat.factorial]
  · rw [show (500/903)*(-r)^2 + (806/903)*(0:ℝ)^2 + (500/903)*r^2 = (1000/903)*r^2 by ring, hr]
    norm_num [Nat.factorial]
  · ring_nf
    norm_num [Nat.factorial]
  · rw [show (500/903)*(-r)^4 + (806/903)*(0:ℝ)^4 + (500/903)*r^4 = (1000/903)*(r^2)^2 by ring, hr]
    norm_num [Nat.factorial]
  · ring_nf
    norm_num [Nat.factorial]
  · rw [show (500/903)*(-r)^6 + (806/903)*(0:ℝ)^6 + (500/903)*r^6 = (1000/903)*(r^2)^3 by ring, hr]
    norm_num [Nat.factorial]

#print axioms target_point

end CrowdSharp.Pareto
