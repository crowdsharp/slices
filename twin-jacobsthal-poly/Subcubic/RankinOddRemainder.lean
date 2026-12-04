import Subcubic.RankinDivisorSum
import Subcubic.RankinEulerProduct
import Subcubic.OddBoard

/-! Rankin bounds for the actual odd-board lower-sieve remainder. -/
namespace Subcubic
open Oppermann
open scoped BigOperators

theorem oddBoard_rankin_remainder_product (m K : ℕ) {z D σ : ℝ}
    (hD : 1 < D) (hσ : 0 < σ) :
    (∑ d ∈ primeSetRemainderDivisors oddPrimeUniverse z D,
      |basicRemainder (oddBoard m K) d|) <
      D^σ * ∏ p ∈ primeWindow 3 z, (1+(p : ℝ)^(-σ)) := by
  have hc := primeSet_rankin_divisor_count_lt oddPrimeUniverse z hD hσ
  rw [oddPrimeWindow_zero_eq] at hc
  apply lt_of_le_of_lt _ hc
  calc
    _ ≤ ∑ _d ∈ primeSetRemainderDivisors oddPrimeUniverse z D, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro d hd
      simpa only [basicRemainder, oddBoard_card] using
        (oddBoard_divisibility_error (odd_prime_remainder_properties hd).2.2.1 m K).le
    _ = _ := by simp

theorem oddBoard_rankin_remainder_exp (hprime : ReciprocalPrimeInput)
    (m K : ℕ) {z D : ℝ} (hz : 100000 ≤ z) (hD : 1 < D) :
    (∑ d ∈ primeSetRemainderDivisors oddPrimeUniverse z D,
      |basicRemainder (oddBoard m K) d|) <
      D^(4/5 : ℝ) * Real.exp (rankinPrimeEnvelope z) := by
  exact (oddBoard_rankin_remainder_product m K hD (by norm_num : (0 : ℝ)<4/5)).trans_le
    (mul_le_mul_of_nonneg_left (rankin_euler_product_bound hprime hz)
      (Real.rpow_nonneg (by linarith) _))

noncomputable def rankinLogBound (s u : ℝ) : ℝ :=
  -s/5*u + rankinPrimePrefix +
    (∫ v in (Real.log 100000)..u, Real.exp (v/5)/v) +
      5*Real.exp (u/5)/(Real.log 100000)^3

theorem rankinLogBound_at_log {z : ℝ} (hz : 0 < z) (s : ℝ) :
    rankinLogBound s (Real.log z) = -s/5*Real.log z + rankinPrimeEnvelope z := by
  unfold rankinLogBound rankinPrimeEnvelope
  rw [Real.rpow_def_of_pos hz]
  simp only [mul_one_div]
  ring

theorem rankin_power_normalization {z : ℝ} (hz : 0 < z) (s : ℝ) :
    (z^s)^(4/5 : ℝ)*Real.exp (rankinPrimeEnvelope z) =
      z^s*Real.exp (rankinLogBound s (Real.log z)) := by
  rw [rankinLogBound_at_log hz, ← Real.rpow_mul hz.le]
  simp only [Real.rpow_def_of_pos hz, ← Real.exp_add]
  congr 1
  ring

theorem oddBoard_rankin_remainder_pointwise (hprime : ReciprocalPrimeInput)
    (m K : ℕ) {z s : ℝ} (hz : 100000 ≤ z) (hs : 0 < s) :
    (∑ d ∈ primeSetRemainderDivisors oddPrimeUniverse z (z^s),
      |basicRemainder (oddBoard m K) d|) <
      z^s*Real.exp (rankinLogBound s (Real.log z)) := by
  have hz1 : 1 < z := by linarith
  have h := oddBoard_rankin_remainder_exp hprime m K hz (Real.one_lt_rpow hz1 hs)
  rwa [rankin_power_normalization (by linarith : 0 < z) s] at h

theorem oddBoard_rankin_remainder_ratio (hprime : ReciprocalPrimeInput)
    (m K : ℕ) {z s : ℝ} (hz : 100000 ≤ z) (hs : 0 < s) :
    (∑ d ∈ primeSetRemainderDivisors oddPrimeUniverse z (z^s),
      |basicRemainder (oddBoard m K) d|)/(z^s) <
      Real.exp (rankinLogBound s (Real.log z)) := by
  apply (div_lt_iff₀ (Real.rpow_pos_of_pos (by linarith : 0 < z) s)).mpr
  simpa only [mul_comm] using oddBoard_rankin_remainder_pointwise hprime m K hz hs

end Subcubic
