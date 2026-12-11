/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ...
   Submit Proof:     POST /api/pareto/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pareto/pareto-girth-planar-vs-edge-density/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification — Planar Graph Girth Requirement g ≥ 3 vs. Maximum Edge-to-Vertex Density g / (g − 2) (`pareto-girth-planar-vs-edge-density`):
    2D forbidden short-cycle girth g vs. maximum planar edge-to-vertex density g/(g−2). -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  3 ≤ x ∧ 1 < y ∧
  ∃ g : ℕ, 3 ≤ g ∧ (g : ℝ) ≤ x ∧
    ∀ (V E F : ℕ),
      g ≤ V → V + F ≥ E + 2 → g * F ≤ 2 * E →
      (E : ℝ) ≤ y * (V : ℝ)

theorem target_point : pareto_pred 7 (7 / 5) := by
  refine ⟨by norm_num, by norm_num, 7, by decide, by norm_num, ?_⟩
  intro V E F _ hEuler hFace
  have h₁ : (E : ℝ) + 2 ≤ (V : ℝ) + F := by exact_mod_cast hEuler
  have h₂ : (7 : ℝ) * F ≤ 2 * E := by exact_mod_cast hFace
  linarith

#print axioms target_point

end CrowdSharp.Pareto
