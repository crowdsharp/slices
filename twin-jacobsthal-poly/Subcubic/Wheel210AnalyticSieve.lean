import Subcubic.Wheel210ConditionedBounds
import Subcubic.Wheel210SubtractionShape
import Subcubic.RankinEndpointLogs

/-! Positivity of the explicit V=5 denominator, so no separate positivity
certificate is needed to apply the analytic sieve bound. -/
namespace Subcubic.Wheel210
open Oppermann

theorem normalized_subtraction_denominator_positive {L u : ℝ}
    (hL : 10 ≤ L) (hu : u ∈ Set.Icc (1:ℝ) 2) :
    0 < L*u+117/50-normalizedSubtractionBudget L u 5-81/100 := by
  have hL0 : 0 ≤ L := by linarith
  have hLp : 0 < L := by linarith
  have hpow : (1000:ℝ) ≤ L^3 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10) hL 3
    norm_num at h
    exact h
  have hv : (5:ℝ)/L^3 ≤ 1/200 := by
    apply (div_le_iff₀ (pow_pos hLp 3)).mpr
    linarith
  have hb : (u-1)*L+(35/8:ℝ) ≤ L+35/8 := by
    have h := add_le_add_right (mul_le_mul_of_nonneg_right
      (show u-1 ≤ 1 by linarith [hu.2]) hL0) (35/8:ℝ)
    simpa only [one_mul] using h
  have hm := mul_le_mul hb hv (div_nonneg (by norm_num : (0:ℝ) ≤ 5) (pow_nonneg hL0 3)) (by linarith : 0 ≤ L+(35/8:ℝ))
  have hc := div_le_div_of_nonneg_right hb (by norm_num : (0:ℝ) ≤ 99999)
  have hl : Real.log u ≤ (7/10:ℝ) := by
    have h := (Real.log_le_log (by linarith [hu.1] : 0 < u) hu.2).trans_lt
      Oppermann.Window2.log_two_bounds.2
    norm_num at h
    linarith
  have ht : (10333/10000:ℝ)*((35/8)*Real.log u+
      ((u-1)*L+35/8)*5/L^3+((u-1)*L+35/8)/99999) ≤ L/100+4 := by
    have hm' : ((u-1)*L+(35/8:ℝ))*5/L^3 ≤ (L+35/8)/200 := by
      simpa only [mul_div_assoc, mul_one_div] using hm
    have hh := add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ) ≤ 35/8)) hm') hc
    have he := mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 10333/10000)
    linarith only [he, hL]
  have hs := mul_le_mul_of_nonneg_right (subtractionMainShape_one_le hu) hL0
  have he : L*u-normalizedSubtractionBudget L u 5 = subtractionMainShape u*L-
      (10333/10000)*((35/8)*Real.log u+((u-1)*L+35/8)*5/L^3+((u-1)*L+35/8)/99999) := by
    unfold normalizedSubtractionBudget subtractionMainShape
    ring
  have hb := sub_le_sub hs ht
  rw [← he] at hb
  linarith only [hb, hL]

theorem analytic_denominator_234_positive {W z : ℝ}
    (hW : 15 ≤ W) (hz : 100000 ≤ z) (hWz : W < z^2) :
    0 < Real.log W+117/50-analyticSubtractionLoss W z-81/100 := by
  by_cases h : W < z
  · rw [analyticSubtractionLoss, if_pos h]
    have hl := Real.log_nonneg (by linarith : 1 ≤ W)
    linarith
  · have hzW := le_of_not_gt h
    have hz1 : 1 < z := by linarith
    have hu := large_prime_log_ratio_bounds hz1 hzW hWz
    have hL : 10 ≤ Real.log z := by
      have hl := Real.log_le_log (by norm_num : (0:ℝ) < 100000) hz
      have hc := rankin_log_cutoff_lower
      linarith
    have hp := normalized_subtraction_denominator_positive hL ⟨hu.1,hu.2.le⟩
    rw [analyticSubtractionLoss, if_neg h, subtractionBudget_eq_normalized hz1 hzW]
    have he : Real.log z*(Real.log W/Real.log z) = Real.log W := by
      field_simp [(Real.log_pos hz1).ne']
    rwa [he] at hp

theorem analytic_denominator_249_positive {W z : ℝ}
    (hW : 121 ≤ W) (hz : 100000 ≤ z) (hWz : W < z^2) :
    0 < Real.log W+249/100-analyticSubtractionLoss W z-81/100 := by
  have h := analytic_denominator_234_positive (by linarith : 15 ≤ W) hz hWz
  linarith

theorem open_interval_selberg_explicit_234 (hgreaves : GreavesLogInput)
    (hprime : ReciprocalPrimeInput) {A B W z : ℝ}
    (hA : 0 ≤ A) (hab : A < B) (hW : 15 ≤ W) (hz : 100000 ≤ z) (hWz : W < z^2)
    (hWsq : W^2 = (25/162)*(B-A)) :
    ((siftedSet (openInterval 210 A B) z).card : ℝ) <
      (B-A)/(Real.log W+117/50-analyticSubtractionLoss W z-81/100) :=
  open_interval_selberg_analytic_upper_234 hgreaves hprime hA hab hW hz hWz hWsq
    (analytic_denominator_234_positive hW hz hWz)

theorem open_interval_selberg_explicit_249 (hgreaves : GreavesLogInput)
    (hprime : ReciprocalPrimeInput) {A B W z : ℝ}
    (hA : 0 ≤ A) (hab : A < B) (hW : 121 ≤ W) (hz : 100000 ≤ z) (hWz : W < z^2)
    (hWsq : W^2 = (25/162)*(B-A)) :
    ((siftedSet (openInterval 210 A B) z).card : ℝ) <
      (B-A)/(Real.log W+249/100-analyticSubtractionLoss W z-81/100) :=
  open_interval_selberg_analytic_upper_249 hgreaves hprime hA hab hW hz hWz hWsq
    (analytic_denominator_249_positive hW hz hWz)

end Subcubic.Wheel210
