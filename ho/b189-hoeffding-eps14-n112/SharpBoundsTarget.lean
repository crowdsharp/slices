import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ho/b189-hoeffding-eps14-n112/ (exclude .lake/) -/


namespace SharpBounds

/-- Hoeffding Tail Ceiling (n = 112, ε = 1/4) (n = 112, ε = 1/4). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  2 * Real.exp (-2 * (112 : ℝ) * ((1 / 4 : ℝ) ^ 2)) ≤ C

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

theorem target_bound : target_pred (1663057438207135768127974323/1000000000000000000000000000000000) := by
  unfold target_pred
  rw [show -2 * (112 : ℝ) * ((1 / 4 : ℝ) ^ 2) = -(14 : ℝ) by norm_num]
  exact hoeffding_integer_ceiling 14 _ (by norm_num) (by norm_num)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
