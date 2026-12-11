import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/- @donor: coprime-divisor-power-ratio | Computes normalized divisor power sums from arbitrary coprime products and prime powers. -/
section CrowdSharpDonor
namespace CrowdSharpDivisorRatio
open scoped BigOperators

noncomputable def ratio (k n : ℕ) : ℝ :=
  (ArithmeticFunction.sigma k n : ℝ) / (n : ℝ)^k

theorem ratio_mul (k : ℕ) {a b : ℕ} (h : a.Coprime b) :
    ratio k (a*b) = ratio k a * ratio k b := by
  unfold ratio
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h, Nat.cast_mul, Nat.cast_mul,
    mul_pow, mul_div_mul_comm]

theorem ratio_prime_pow (k : ℕ) {p e : ℕ} (h : p.Prime) :
    ratio k (p^e) = ((∑ j ∈ Finset.range (e+1), p^(j*k) : ℕ) : ℝ) / ((p^e : ℕ) : ℝ)^k := by
  rw [ratio, ArithmeticFunction.sigma_apply_prime_pow h]

theorem divisor_sum_cast (n : ℕ) :
    (∑ d ∈ (Finset.Icc 1 n).filter (fun d => d ∣ n), (d : ℝ)) =
      (ArithmeticFunction.sigma 1 n : ℝ) := by
  have hdiv : (Finset.Icc 1 n).filter (fun d => d ∣ n) = n.divisors := by
    ext d
    simp only [Nat.divisors, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [hdiv, ArithmeticFunction.sigma_one_apply, Nat.cast_sum]

example : ratio 1 (3^2) = 13/9 := by
  rw [ratio_prime_pow 1 (by norm_num : Nat.Prime 3)]
  norm_num [Finset.sum_range_succ]

end CrowdSharpDivisorRatio
end CrowdSharpDonor
/- @end_donor -/

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under slices/ro/b46-robin-colossally-abundant-55440-ratio-upper/ (exclude .lake/) -/



namespace SharpBounds

/-- Robin Normalized Abundancy Ratio σ(55440) / (55440 · log log 55440) ≤ C (First Colossally Abundant Past 5040) (`sigma(55440) / (55440 * log(log 55440)) <= C  (9/5 -> sharp 1.7512465... < e^gamma)`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let u : ℝ := (((Nat.divisors 55440).sum id : ℕ) : ℝ) / (55440 * Real.log (Real.log 55440))
  (∑ j ∈ Finset.range 21, (1 : ℕ)) = 21 ∧
  (u ≤ C)

namespace Rat

/-- The first `N` terms of the atanh-series lower bound for `log q`. -/
def logSeriesLower (q : Rat) (N : Nat) : Rat :=
  2 * Finset.sum (Finset.range N)
    (fun i => ((q - 1) / (q + 1)) ^ (2 * i + 1) / (2 * i + 1 : Nat))

/-- The atanh-series lower bound plus a geometric majorant for its tail. -/
def logSeriesUpper (q : Rat) (N : Nat) : Rat :=
  logSeriesLower q N +
    2 * ((q - 1) / (q + 1)) ^ (2 * N + 1) /
      (1 - ((q - 1) / (q + 1)) ^ 2)

/-- The rational lower certificate is at most the real logarithm. -/
theorem logSeriesLower_le_log {q : Rat} (hq : 1 ≤ q) (N : Nat) :
    (logSeriesLower q N : Real) ≤ Real.log (q : Real) := by
  have hqR : (1 : Real) ≤ q := by exact_mod_cast hq
  have hDen : (0 : Real) < (q : Real) + 1 := by linarith
  have hz0 : (0 : Real) ≤ ((q : Real) - 1) / ((q : Real) + 1) :=
    div_nonneg (by linarith) hDen.le
  have hz1 : ((q : Real) - 1) / ((q : Real) + 1) < 1 := by
    apply (div_lt_one hDen).mpr
    linarith
  have hRatio :
      (1 + ((q : Real) - 1) / ((q : Real) + 1)) /
        (1 - ((q : Real) - 1) / ((q : Real) + 1)) = (q : Real) := by
    field_simp
    ring
  have h := Real.sum_range_le_log_div hz0 hz1 N
  rw [hRatio] at h
  unfold logSeriesLower
  push_cast
  linarith

/-- The real logarithm is at most the rational upper certificate. -/
theorem log_le_logSeriesUpper {q : Rat} (hq : 1 ≤ q) (N : Nat) :
    Real.log (q : Real) ≤ (logSeriesUpper q N : Real) := by
  have hqR : (1 : Real) ≤ q := by exact_mod_cast hq
  have hDen : (0 : Real) < (q : Real) + 1 := by linarith
  have hz0 : (0 : Real) ≤ ((q : Real) - 1) / ((q : Real) + 1) :=
    div_nonneg (by linarith) hDen.le
  have hz1 : ((q : Real) - 1) / ((q : Real) + 1) < 1 := by
    apply (div_lt_one hDen).mpr
    linarith
  have hRatio :
      (1 + ((q : Real) - 1) / ((q : Real) + 1)) /
        (1 - ((q : Real) - 1) / ((q : Real) + 1)) = (q : Real) := by
    field_simp
    ring
  have h := Real.log_div_le_sum_range_add hz0 hz1 N
  rw [hRatio] at h
  unfold logSeriesUpper logSeriesLower
  push_cast
  rw [mul_div_assoc]
  linarith

end Rat

open Real
private theorem log_of_scaled (q : ℚ) (k t : ℕ) (lo hi : ℚ) (hq : 1 ≤ q)
    (hl : lo ≤ k * (693147180/10^9 : ℚ) + Rat.logSeriesLower q t)
    (hu : k * (693147181/10^9 : ℚ) + Rat.logSeriesUpper q t ≤ hi) :
    (lo : ℝ) ≤ log ((2:ℝ)^k * q) ∧ log ((2:ℝ)^k * q) ≤ hi := by
  have hpos : (0 : ℝ) < q := by exact_mod_cast (lt_of_lt_of_le (by norm_num : (0:ℚ)<1) hq)
  rw [log_mul (by positivity) hpos.ne', log_pow]
  have hlo := (Rat.cast_le (K := ℝ)).2 hl
  have hhi := (Rat.cast_le (K := ℝ)).2 hu
  push_cast at hlo hhi
  constructor
  · apply hlo.trans
    apply add_le_add _ (Rat.logSeriesLower_le_log hq t)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith only [log_two_gt_d9]
  · apply le_trans _ hhi
    apply add_le_add _ (Rat.log_le_logSeriesUpper hq t)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith only [log_two_lt_d9]
private theorem log55440 : ((21846113/2000000) : ℝ) ≤ log 55440 ∧ log 55440 ≤ (13653821/1250000) := by
  convert log_of_scaled (3465/2048) 15 14 (21846113/2000000) (13653821/1250000) (by decide +kernel) (by decide +kernel) (by decide +kernel) using 1 <;> norm_num
private theorem loglog55440 : ((23908757/10000000) : ℝ) ≤ log (21846113/2000000) ∧ log (21846113/2000000) ≤ (597719/250000) := by
  convert log_of_scaled (21846113/16000000) 3 14 (23908757/10000000) (597719/250000) (by decide +kernel) (by decide +kernel) (by decide +kernel) using 1 <;> norm_num

theorem target_bound : target_pred (87562331/50000000) := by
  unfold target_pred
  refine ⟨by simp, ?_⟩
  have hg : CrowdSharpDivisorRatio.ratio 1 55440 = 232128 / 55440 := by
    rw [show (55440 : ℕ) = 2^4 * 3^2 * 5^1 * 7^1 * 11^1 by decide,
      CrowdSharpDivisorRatio.ratio_mul 1 (by decide : (2^4 * 3^2 * 5^1 * 7^1 : ℕ).Coprime (11^1)),
      CrowdSharpDivisorRatio.ratio_mul 1 (by decide : (2^4 * 3^2 * 5^1 : ℕ).Coprime (7^1)),
      CrowdSharpDivisorRatio.ratio_mul 1 (by decide : (2^4 * 3^2 : ℕ).Coprime (5^1)),
      CrowdSharpDivisorRatio.ratio_mul 1 (by decide : (2^4 : ℕ).Coprime (3^2)),
      CrowdSharpDivisorRatio.ratio_prime_pow 1 (by norm_num : Nat.Prime 2),
      CrowdSharpDivisorRatio.ratio_prime_pow 1 (by norm_num : Nat.Prime 3),
      CrowdSharpDivisorRatio.ratio_prime_pow 1 (by norm_num : Nat.Prime 5),
      CrowdSharpDivisorRatio.ratio_prime_pow 1 (by norm_num : Nat.Prime 7),
      CrowdSharpDivisorRatio.ratio_prime_pow 1 (by norm_num : Nat.Prime 11)]
    norm_num [Finset.sum_range_succ]
  have hsum : ArithmeticFunction.sigma 1 55440 = 232128 := by
    unfold CrowdSharpDivisorRatio.ratio at hg
    norm_num only [pow_one, Nat.cast_ofNat] at hg
    have he : (ArithmeticFunction.sigma 1 55440 : ℝ) = (232128 : ℝ) := by
      linarith only [hg]
    apply Nat.cast_inj (R := ℝ) |>.mp
    exact he
  have hd : (Nat.divisors 55440).sum id = ArithmeticFunction.sigma 1 55440 := by
    simpa only [id_eq] using (ArithmeticFunction.sigma_one_apply 55440).symm
  rw [hd, hsum]
  have h := loglog55440.1.trans (Real.log_le_log (by norm_num) log55440.1)
  apply (div_le_iff₀ (mul_pos (by norm_num) (by linarith only [h]))).2
  norm_num only [Nat.cast_ofNat]
  linarith only [h]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
