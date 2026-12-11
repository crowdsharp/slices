import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ...
   Submit Proof:     POST /api/pareto/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pareto/pareto-kahn-kalai-groundset-vs-threshold-gap/ -/



open scoped Classical

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification — Singleton Clutter Size n vs. Park–Pham / Kahn–Kalai Threshold-to-Expectation Ratio p_c(ℋ_n) / q(ℋ_n) (`pareto-kahn-kalai-groundset-vs-threshold-gap`):
    2D ground-set size n vs. threshold-to-expectation ratio p_c / q Pareto frontier on singleton hypergraphs (1 ≤ n ≤ 8). -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  1 ≤ x ∧ 1 ≤ y ∧
  ∃ n : ℕ, 1 ≤ n ∧ n ≤ 8 ∧
    x ≤ (n : ℝ) ∧
    y ≤ (2 * (n : ℝ)) * (1 - ((2 : ℝ) ^ (-(1 : ℝ) / (n : ℝ))))

theorem target_point : pareto_pred (8) (53/40) := by
  refine ⟨by norm_num, by norm_num, 8, by decide, by decide, by norm_num, ?_⟩
  have hpow : ((2 : ℝ) ^ (-(1 : ℝ) / 8)) ^ (8 : ℕ) = 1 / 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ))]
    norm_num [Real.rpow_neg_one]
  have hlt : (2 : ℝ) ^ (-(1 : ℝ) / 8) ≤ 587 / 640 := by
    by_contra! h
    have hbad := pow_lt_pow_left₀ h (by norm_num : (0 : ℝ) ≤ 587 / 640) (by decide : 8 ≠ 0)
    rw [hpow] at hbad
    norm_num at hbad
  norm_num only [Nat.cast_ofNat]
  linarith only [hlt]

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
