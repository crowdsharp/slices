/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit OR PR to https://github.com/crowdsharp/slices under slices/ra/b39-ramanujan-divisor-square-sum-n200-upper/ (exclude .lake/) -/

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Classical

namespace SharpBounds

/-- Ramanujan Sum-of-Squared-Divisors Ratio (∑_{n=1}^{200} d(n)²) / (200 (log 200)³) ≤ C (`(sum_{n=1}^{200} d(n)^2) / (200 * (log 200)^3) <= C  (0.277473... vs asymptotic 1/pi^2 = 0.101321...)`). -/
def target_pred (C : ℝ) : Prop :=
  ((((Finset.Icc 1 200).sum (fun n => (((Finset.Icc 1 n).filter (fun d => d ∣ n)).card) ^ 2) : ℕ) : ℝ)) ≤ C * (200 * (Real.log 200) ^ 3)

end SharpBounds

namespace SharpBounds

private theorem log200_lower : 5.298317364 ≤ Real.log 200 := by
  have hs := Real.hasSum_log_one_add_inv (a := 4) (by norm_num)
  have h := hs.summable.sum_le_tsum (Finset.range 5) (fun i _ => by positivity)
  rw [hs.tsum_eq] at h
  norm_num [Finset.sum_range_succ] at h
  rw [show (200:ℝ) = 2^7 * (5/4)^2 by norm_num, Real.log_mul (by norm_num) (by norm_num),
    Real.log_pow, Real.log_pow]
  linarith [Real.log_two_gt_d9]

theorem sum_squares_200 : (∑ n ∈ Finset.Icc 1 200,
    ((Finset.Icc 1 n).filter (fun d => d ∣ n)).card ^ 2) = 8254 := by decide +kernel

theorem target_bound : target_pred (277472894/1000000000) := by
  unfold target_pred
  rw [sum_squares_200]
  have h := pow_le_pow_left₀ (by norm_num) log200_lower 3
  norm_num at h ⊢
  linarith

end SharpBounds
set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
