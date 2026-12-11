/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ...
   Submit Proof:     POST /api/pareto/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pareto/pareto-kantorovich-condition-number-vs-gd-contraction/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification — SPD Spectral Condition Number κ vs. Exact Steepest-Descent Energy Contraction ((κ − 1)/(κ + 1))² (`pareto-kantorovich-condition-number-vs-gd-contraction`):
    2D condition number κ ∈ [1, 25] vs. Kantorovich steepest-descent contraction factor ((κ−1)/(κ+1))² frontier. -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  1 ≤ x ∧ 0 ≤ y ∧
  ∃ κ : ℝ, 1 ≤ κ ∧ κ ≤ 25 ∧
    x ≤ κ ∧ ((κ - 1) / (κ + 1)) ^ 2 ≤ y

theorem target_point : pareto_pred 9 (16/25) := by
  exact ⟨by norm_num, by norm_num, 9, by norm_num, by norm_num, le_rfl, by norm_num⟩

#print axioms target_point

end CrowdSharp.Pareto
