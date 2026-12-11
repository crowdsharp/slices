import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum.Ineq

set_option maxHeartbeats 400000

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ...
   Submit Proof:     POST /api/pareto/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pareto/pareto-bregman-degree-vs-permanent-growth-rate/ -/



open scoped Classical

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification — Regular Bipartite Degree d vs. Bregman–Minc Per-Vertex Permanent Base (d!)^{1/d} (`pareto-bregman-degree-vs-permanent-growth-rate`):
    2D degree d vs. per-vertex permanent base (d!)^{1/d} Pareto frontier for d-regular 0-1 matrices (1 ≤ d ≤ 6). -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  1 ≤ x ∧ 1 ≤ y ∧
  ∃ d : ℕ, 1 ≤ d ∧ d ≤ 6 ∧
    x ≤ (d : ℝ) ∧
    ((Nat.factorial d : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ≤ y

theorem target_point : pareto_pred (1) (1) := by
  refine ⟨le_rfl, le_rfl, 1, le_rfl, by decide, le_rfl, ?_⟩
  rw [Nat.factorial_one, Nat.cast_one, Real.one_rpow]

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
