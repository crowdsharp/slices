/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ...
   Submit Proof:     POST /api/pareto/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pareto/spec_pareto_w11_redundancy_n_vs_bits/ -/

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Insert

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Length n vs. Parity Floor log₂ V₂(n, 3) -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  15 ≤ x ∧ 9 ≤ y ∧ ∃ n ∈ ({15, 31, 63} : Finset ℕ), x ≤ (n : ℝ) ∧ Real.log ((∑ j ∈ Finset.range 4, Nat.choose n j : ℕ) : ℝ) / Real.log 2 ≤ y

theorem target_point : pareto_pred 63 (660 / 43) := by
  unfold pareto_pred
  refine ⟨by norm_num, by norm_num, 63, by simp, by norm_num, ?_⟩
  have hv : (∑ j ∈ Finset.range 4, Nat.choose 63 j : ℕ) = 41728 := by
    norm_num [Finset.sum_range_succ, Nat.choose_eq_descFactorial_div_factorial,
      Nat.descFactorial, Nat.factorial]
  rw [hv]
  have h : (41728 : ℝ) ^ (43 : ℕ) ≤ (2 : ℝ) ^ (660 : ℕ) := by
    exact_mod_cast (show (41728 : ℕ) ^ 43 ≤ 2 ^ 660 by decide +kernel)
  have hl := Real.log_le_log (pow_pos (by norm_num) _) h
  rw [Real.log_pow, Real.log_pow] at hl
  apply (div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).2
  calc
    _ ≤ (660 : ℝ) * Real.log 2 / 43 :=
      (le_div_iff₀ (by norm_num)).2 (by simpa only [mul_comm (Real.log (41728 : ℝ)), Nat.cast_ofNat] using hl)
    _ = _ := by ring

#print axioms target_point

end CrowdSharp.Pareto
