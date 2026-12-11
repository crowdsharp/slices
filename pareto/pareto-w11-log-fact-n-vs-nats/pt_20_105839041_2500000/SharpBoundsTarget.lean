/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ...
   Submit Proof:     POST /api/pareto/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pareto/spec_pareto_w11_log_fact_n_vs_nats/ -/

import Mathlib.Analysis.SpecialFunctions.Log.Sum
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Insert
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.BigOperators
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Elements n vs. Sorting Entropy ln(n!) -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  5 ≤ x ∧ 1 ≤ y ∧ ∃ n ∈ ({5, 10, 20} : Finset ℕ), (n : ℝ) ≤ x ∧ y ≤ ∑ k ∈ Finset.Icc 1 n, Real.log (k : ℝ)

set_option maxRecDepth 4096 in
private theorem normalized_log_bound :
    (0.05363844 : ℝ) ≤ Real.log (2432902008176640000 / 2 ^ (61 : ℕ)) := by
  let x : ℝ := 1 - 2432902008176640000 / 2 ^ (61 : ℕ)
  have hx : x ≤ 0 := by norm_num [x]
  have hx' : |x| < 1 := by rw [abs_of_nonpos hx]; norm_num [x]
  have h := (abs_le.mp (Real.abs_log_sub_add_sum_range_le hx' 8)).1
  rw [abs_of_nonpos hx, show 1 - x = (2432902008176640000 / 2 ^ (61 : ℕ) : ℝ) by
    dsimp [x]; ring] at h
  norm_num [x] at h ⊢
  linarith only [h]

theorem target_point : pareto_pred 20 (105839041 / 2500000) := by
  unfold pareto_pred
  refine ⟨by norm_num, by norm_num, 20, by simp, by norm_num, ?_⟩
  have hI : Finset.Icc 1 20 = Finset.Ioc (0 : ℕ) 20 := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [hI, Real.sum_log_eq_log_factorial, show Nat.factorial 20 = 2432902008176640000 by decide +kernel]
  have h := normalized_log_bound
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num only [Nat.cast_ofNat] at h
  linarith only [h, Real.log_two_gt_d9]

#print axioms target_point

end CrowdSharp.Pareto
