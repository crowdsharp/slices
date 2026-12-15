import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under va/b145-van-lint-wilson-log-n6/ (exclude .lake/) -/


namespace SharpBounds

/-- Van Lint–Wilson Log Latin-Square Bound (n = 6) (n = 6). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ∑ j ∈ Finset.Icc 1 6, Real.log ((Nat.factorial j : ℕ) : ℝ) / (j : ℝ)

private theorem logFactorial2 : (6931471803/10000000000:ℝ) ≤ Real.log (2:ℝ) := by
  linarith only [Real.log_two_gt_d9]

private theorem logFactorial3 : (447939867177/250000000000:ℝ) ≤ Real.log (6:ℝ) := by
  have hlocal := Real.sum_range_le_log_div (x := (1/5:ℝ)) (by norm_num) (by norm_num) 11
  have series_arg_hlocal : (1 + (1/5:ℝ)) / (1 - (1/5:ℝ)) = (3/2:ℝ) := by norm_num
  rw [series_arg_hlocal] at hlocal
  norm_num [Finset.sum_range_succ] at hlocal
  have he : (6:ℝ) = (3/2:ℝ) * (2:ℝ)^(2:ℕ) := by norm_num
  rw [he, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
  linarith only [hlocal, Real.log_two_gt_d9]

private theorem logFactorial4 : (794513457327/250000000000:ℝ) ≤ Real.log (24:ℝ) := by
  have hlocal := Real.sum_range_le_log_div (x := (1/5:ℝ)) (by norm_num) (by norm_num) 11
  have series_arg_hlocal : (1 + (1/5:ℝ)) / (1 - (1/5:ℝ)) = (3/2:ℝ) := by norm_num
  rw [series_arg_hlocal] at hlocal
  norm_num [Finset.sum_range_succ] at hlocal
  have he : (24:ℝ) = (3/2:ℝ) * (2:ℝ)^(4:ℕ) := by norm_num
  rw [he, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
  linarith only [hlocal, Real.log_two_gt_d9]

private theorem logFactorial5 : (2393745870611/500000000000:ℝ) ≤ Real.log (120:ℝ) := by
  have hlocal := Real.sum_range_le_log_div (x := (7/23:ℝ)) (by norm_num) (by norm_num) 11
  have series_arg_hlocal : (1 + (7/23:ℝ)) / (1 - (7/23:ℝ)) = (15/8:ℝ) := by norm_num
  rw [series_arg_hlocal] at hlocal
  norm_num [Finset.sum_range_succ] at hlocal
  have he : (120:ℝ) = (15/8:ℝ) * (2:ℝ)^(6:ℕ) := by norm_num
  rw [he, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
  linarith only [hlocal, Real.log_two_gt_d9]

private theorem logFactorial6 : (657925120967/100000000000:ℝ) ≤ Real.log (720:ℝ) := by
  have hlocal := Real.sum_range_le_log_div (x := (13/77:ℝ)) (by norm_num) (by norm_num) 11
  have series_arg_hlocal : (1 + (13/77:ℝ)) / (1 - (13/77:ℝ)) = (45/32:ℝ) := by norm_num
  rw [series_arg_hlocal] at hlocal
  norm_num [Finset.sum_range_succ] at hlocal
  have he : (720:ℝ) = (45/32:ℝ) * (2:ℝ)^(9:ℕ) := by norm_num
  rw [he, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
  linarith only [hlocal, Real.log_two_gt_d9]

theorem target_bound : target_pred (189619021/50000000) := by
  unfold target_pred
  have h : Finset.Icc (1:ℕ) 6 = ({1, 2, 3, 4, 5, 6} : Finset ℕ) := by decide +kernel
  rw [h]
  norm_num [Finset.sum_insert, Finset.sum_singleton, Nat.factorial_succ, Real.log_one]
  linarith only [logFactorial2, logFactorial3, logFactorial4, logFactorial5, logFactorial6]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
