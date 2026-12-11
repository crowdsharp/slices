/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ...
   Submit Proof:     POST /api/pareto/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pareto/pareto-kruskal-katona-edge-density-vs-triangle-density/ -/

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification — Clique Edge Budget m = C(r, 2) vs. Kruskal–Katona Maximum Triangle Count C(r, 3) (`pareto-kruskal-katona-edge-density-vs-triangle-density`):
    2D edge count m vs. Kruskal–Katona maximum triangle count t(G) frontier across 3 ≤ m ≤ 21. -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  3 ≤ x ∧ 1 ≤ y ∧
  ∃ r : ℕ, 3 ≤ r ∧ r ≤ 7 ∧
    (Nat.choose r 2 : ℝ) ≤ x ∧
    y ≤ (Nat.choose r 3 : ℝ)

theorem target_point : pareto_pred 21 35 := by
  refine ⟨by norm_num, by norm_num, 7, by decide, by decide, ?_, ?_⟩
  · change ((21 : ℕ) : ℝ) ≤ 21
    norm_num
  · change 35 ≤ ((35 : ℕ) : ℝ)
    norm_num

#print axioms target_point

end CrowdSharp.Pareto
