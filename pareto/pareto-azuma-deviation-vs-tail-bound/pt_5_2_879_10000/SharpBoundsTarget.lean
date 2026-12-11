/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ...
   Submit Proof:     POST /api/pareto/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pareto/pareto-azuma-deviation-vs-tail-bound/ -/

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification — Normalized Martingale Deviation t / √V vs. Two-Sided Azuma–Hoeffding Tail 2 exp(−t² / (2V)) (`pareto-azuma-deviation-vs-tail-bound`):
    2D normalized martingale deviation margin t/√V vs. two-sided Azuma-Hoeffding tail probability. -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  0 < x ∧ 0 < y ∧
  ∀ V : ℝ, 0 < V →
    ∃ s : ℝ, 0 < s ∧
      2 * Real.exp (-s * (x * Real.sqrt V) + ((s ^ 2) * V) / 2) ≤ y

theorem target_point : pareto_pred (5/2) (879/10000) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro V hV
  have hx : 0 < Real.sqrt V := Real.sqrt_pos.mpr hV
  refine ⟨(5/2)/Real.sqrt V, by positivity, ?_⟩
  have hs := Real.sq_sqrt hV.le
  have he : -((5/2)/Real.sqrt V)*((5/2)*Real.sqrt V) + ((5/2)/Real.sqrt V)^2*V/2 =
      -(25/8 : ℝ) := by
    field_simp [hx.ne']
    nlinarith only [hs]
  rw [he, Real.exp_neg, ← div_eq_mul_inv]
  apply (div_le_iff₀ (Real.exp_pos _)).2
  have h := Real.sum_le_exp_of_nonneg (show (0:ℝ) ≤ 25/8 by norm_num) 16
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

#print axioms target_point

end CrowdSharp.Pareto
