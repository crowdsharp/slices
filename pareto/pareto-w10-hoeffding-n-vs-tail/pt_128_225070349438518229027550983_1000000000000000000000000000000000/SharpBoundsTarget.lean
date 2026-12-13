import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: CrowdSharp.Pareto.pareto_pred (x y : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ... inside `namespace CrowdSharp.Pareto` (standard axioms only)
   Submit Proof:     POST /api/pareto/submit (JSON `slug`: `pareto-w10-hoeffding-n-vs-tail`) -/



namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Samples n vs. Hoeffding Tail (ε = 1/4) -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  32 ≤ x ∧ 0 < y ∧ ∃ n ∈ ({32, 64, 128} : Finset ℕ), (n : ℝ) ≤ x ∧ 2 * Real.exp (-2 * (n : ℝ) * ((1 / 4 : ℝ) ^ 2)) ≤ y

private theorem exp_one_rational_lower : (2718281828459045235360287/1000000000000000000000000 : ℝ) ≤ Real.exp 1 := by
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (x := 1) (by norm_num) 25)
  norm_num [Finset.sum_range_succ, Nat.factorial]

/-- Upper bound for the integer-exponent Hoeffding ceiling, checked by rational arithmetic. -/
theorem hoeffding_integer_ceiling (m : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (h : 2 ≤ C * (2718281828459045235360287/1000000000000000000000000 : ℝ)^m) :
    2 * Real.exp (-(m : ℝ)) ≤ C := by
  rw [Real.exp_neg, ← mul_one (m : ℝ), Real.exp_nat_mul, ← div_eq_mul_inv]
  apply (div_le_iff₀ (pow_pos (Real.exp_pos _) _)).mpr
  exact h.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by norm_num) exp_one_rational_lower m) hC)

theorem target_point : pareto_pred (128) (225070349438518229027550983/1000000000000000000000000000000000) := by
  refine ⟨by norm_num, by norm_num, 128, by decide, by norm_num, ?_⟩
  rw [show -2 * ((128 : ℕ) : ℝ) * ((1 / 4 : ℝ)^2) = -(16 : ℝ) by norm_num]
  exact hoeffding_integer_ceiling 16 _ (by norm_num) (by norm_num)

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
