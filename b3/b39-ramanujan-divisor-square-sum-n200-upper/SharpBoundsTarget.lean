import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/- @donor: power-logarithm-normalization | Normalizes exact positive-data bounds by powers of log using symbolic powers of 2 and 5. -/
section CrowdSharpDonor
namespace CrowdSharpLogNormalization

theorem log_two_five_lower (i j : ℕ) :
    (i : ℝ) * 0.6931471803 + (j : ℝ) * 1.6094379123 ≤
      Real.log ((2 : ℝ)^i * (5 : ℝ)^j) := by
  have h2 : (2 : ℝ)^i ≠ 0 := pow_ne_zero _ (by norm_num)
  have h5 : (5 : ℝ)^j ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [Real.log_mul h2 h5, Real.log_pow, Real.log_pow]
  exact add_le_add
    (mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg i))
    (mul_le_mul_of_nonneg_left Real.log_five_gt_d9.le (Nat.cast_nonneg j))

theorem powerLogBound (count C x lower : ℝ) (k : ℕ)
    (hc : 0 ≤ C) (hx : 0 ≤ x) (hl : 0 ≤ lower) (hlog : lower ≤ Real.log x)
    (h : count ≤ C * (x * lower^k)) : count ≤ C * (x * (Real.log x)^k) :=
  h.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl hlog k) hx) hc)

example : (4.605170185 : ℝ) ≤ Real.log 100 := by
  have h := log_two_five_lower 2 2
  norm_num at h ⊢
  linarith only [h]

end CrowdSharpLogNormalization
end CrowdSharpDonor
/- @end_donor -/

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under slices/ra/b39-ramanujan-divisor-square-sum-n200-upper/ (exclude .lake/) -/



open Classical

namespace SharpBounds

/-- Ramanujan Sum-of-Squared-Divisors Ratio (∑_{n=1}^{200} d(n)²) / (200 (log 200)³) ≤ C (`(sum_{n=1}^{200} d(n)^2) / (200 * (log 200)^3) <= C  (0.277473... vs asymptotic 1/pi^2 = 0.101321...)`). -/
def target_pred (C : ℝ) : Prop :=
  ((((Finset.Icc 1 200).sum (fun n => (((Finset.Icc 1 n).filter (fun d => d ∣ n)).card) ^ 2) : ℕ) : ℝ)) ≤ C * (200 * (Real.log 200) ^ 3)

theorem sum_squares_200 : (∑ n ∈ Finset.Icc 1 200,
    ((Finset.Icc 1 n).filter (fun d => d ∣ n)).card ^ 2) = 8254 := by decide +kernel

theorem target_bound : target_pred (27747289347/100000000000) := by
  unfold target_pred
  rw [sum_squares_200]
  have hl := CrowdSharpLogNormalization.log_two_five_lower 3 2
  norm_num at hl
  exact CrowdSharpLogNormalization.powerLogBound _ _ 200 5.298317365 3
    (by norm_num) (by norm_num) (by norm_num) (by linarith only [hl]) (by norm_num)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
