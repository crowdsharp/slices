/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ...
   Submit Proof:     POST /api/pareto/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pareto/pareto-goldreich-levin-correlation-vs-list-size/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification — Hard-Core Distinguishing Advantage ε vs. Goldreich–Levin Walsh–Hadamard List Ceiling 1 / (4ε²) (`pareto-goldreich-levin-correlation-vs-list-size`):
    2D Goldreich–Levin distinguishing bias ε vs. Parseval candidate-secret list ceiling 1 / (4ε²). -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  0 < x ∧ x ≤ 1 / 2 ∧ 1 ≤ y ∧
  ∃ ε : ℝ, 1 / 16 ≤ ε ∧ ε ≤ 1 / 2 ∧
    ε ≤ x ∧
    1 / (4 * (ε ^ 2)) ≤ y

theorem target_point : pareto_pred (1/2) 1 := by
  exact ⟨by norm_num,by norm_num,by norm_num,1/2,by norm_num,by norm_num,by norm_num,by norm_num⟩

#print axioms target_point

end CrowdSharp.Pareto
