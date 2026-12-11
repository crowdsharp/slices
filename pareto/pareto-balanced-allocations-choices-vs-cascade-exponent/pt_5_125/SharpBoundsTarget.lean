/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ...
   Submit Proof:     POST /api/pareto/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pareto/pareto-balanced-allocations-choices-vs-cascade-exponent/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification — Sampled Bin Choices d vs. Azar–Broder–Karlin–Upfal Doubly-Exponential Tail Decay Base (1/2)^{d^k} (`pareto-balanced-allocations-choices-vs-cascade-exponent`):
    2D hash-choice budget d vs. 3-step layered tail exponent d³ across 2 ≤ d ≤ 5. -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  2 ≤ x ∧ 8 ≤ y ∧
  ∃ d : ℕ, 2 ≤ d ∧ d ≤ 5 ∧
    (d : ℝ) ≤ x ∧
    y ≤ ((d ^ 3 : ℕ) : ℝ)

theorem target_point : pareto_pred 5 125 := by
  exact ⟨by norm_num,by norm_num,5,by decide,by decide,by norm_num,by norm_num⟩

#print axioms target_point

end CrowdSharp.Pareto
