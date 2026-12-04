import Subcubic.RankinEndpointNumeric01
import Subcubic.RankinEndpointNumeric02
import Subcubic.RankinEndpointNumeric03
import Subcubic.RankinEndpointNumeric04
import Subcubic.RankinEndpointNumeric05
import Subcubic.RankinEndpointNumeric06

/-! Certified V=5 Rankin remainder budgets on all three damped windows. -/
namespace Subcubic
open Oppermann
open scoped BigOperators

def rankinExpPartialQ (t : ℚ) (m : ℕ) : ℚ :=
  ∑ j ∈ Finset.range m, t^j/(j.factorial : ℚ)

theorem rankinExpPartialQ_cast (t : ℚ) (m : ℕ) :
    (rankinExpPartialQ t m : ℝ) = ∑ j ∈ Finset.range m, (t : ℝ)^j/(j.factorial : ℝ) := by
  unfold rankinExpPartialQ
  push_cast
  rfl

theorem rankin_exp_negative_le_of_rat {t B : ℚ} {m : ℕ}
    (ht : 0 ≤ t) (hB : 0 ≤ B) (hc : 1 ≤ B*rankinExpPartialQ t m) :
    Real.exp (-(t : ℝ)) ≤ (B : ℝ) := by
  have h : ((1 : ℚ) : ℝ) ≤ ((B*rankinExpPartialQ t m : ℚ) : ℝ) := Rat.cast_le.mpr hc
  push_cast at h
  rw [rankinExpPartialQ_cast] at h
  have hs := Real.sum_le_exp_of_nonneg (by exact_mod_cast ht : (0 : ℝ) ≤ t) m
  have hp : (1 : ℝ) ≤ (B : ℝ)*Real.exp t :=
    h.trans (mul_le_mul_of_nonneg_left hs (by exact_mod_cast hB))
  have hd := (div_le_iff₀ (Real.exp_pos (t : ℝ))).mpr hp
  simpa only [Real.exp_neg, one_div] using hd

theorem rankin_remainder_ratio_of_endpoint_budgets (hprime : ReciprocalPrimeInput)
    (m K : ℕ) {z s u₀ u₁ G B : ℝ} (hz : 100000 ≤ z) (hs : 0 < s)
    (hu₀ : Real.log 100000 ≤ u₀) (hlo : u₀ ≤ Real.log z) (hhi : Real.log z ≤ u₁)
    (hG₀ : rankinExplicitLogBound (65528347/10000000) s u₀ ≤ G)
    (hG₁ : rankinExplicitLogBound (65528347/10000000) s u₁ ≤ G)
    (hB : Real.exp G ≤ B) :
    (∑ d ∈ primeSetRemainderDivisors oddPrimeUniverse z (z^s),
      |basicRemainder (oddBoard m K) d|)/(z^s) < B := by
  have hm := rankinLogBound_le_max s (rankin_cutoff_log_gt_five.le.trans hu₀) hlo hhi
  have hg : max (rankinLogBound s u₀) (rankinLogBound s u₁) ≤ G :=
    max_le ((rankinLogBound_le_explicit rankinPrimePrefix_le_certified s u₀).trans hG₀)
      ((rankinLogBound_le_explicit rankinPrimePrefix_le_certified s u₁).trans hG₁)
  exact (oddBoard_rankin_remainder_ratio hprime m K hz hs).trans_le
    ((Real.exp_le_exp.mpr (hm.trans hg)).trans hB)

theorem rankin_window_01_exp_budget : Real.exp ((-210399/100000) : ℝ) ≤ ((609844003/5000000000) : ℝ) := by
  have h := rankin_exp_negative_le_of_rat (t := -((-210399/100000) : ℚ)) (B := ((609844003/5000000000) : ℚ)) (m := 24)
    (by norm_num) (by norm_num) (by decide +kernel)
  norm_num at h ⊢
  exact h

theorem rankin_window_01_remainder_ratio (hprime : ReciprocalPrimeInput) (m K : ℕ)
    {z : ℝ} (hz : 100000 ≤ z)
    (hlo : Real.log (95*10^37 : ℝ)/(15/2) ≤ Real.log z)
    (hhi : Real.log z ≤ Real.log (10^41 : ℝ)/(15/2)) :
    (∑ d ∈ primeSetRemainderDivisors oddPrimeUniverse z (z^((77/20) : ℝ)),
      |basicRemainder (oddBoard m K) d|)/(z^((77/20) : ℝ)) < ((609844003/5000000000) : ℝ) := by
  have hb0 := rankin_log_endpoint_01_bounds
  have hb1 := rankin_log_endpoint_02_bounds
  have ha0 : Real.log 100000 ≤ Real.log (95*10^37 : ℝ)/(15/2) := by linarith [rankin_log_cutoff_bounds.2]
  have ha1 : Real.log 100000 ≤ Real.log (10^41 : ℝ)/(15/2) := by linarith [rankin_log_cutoff_bounds.2]
  apply rankin_remainder_ratio_of_endpoint_budgets hprime m K hz (by norm_num) ha0 hlo hhi
  · exact (rankin_endpoint_01_bound ha0 hb0.1 hb0.2).trans (by norm_num : ((-2220943/1000000) : ℝ) ≤ (-210399/100000))
  · exact (rankin_endpoint_02_bound ha1 hb1.1 hb1.2).trans (by norm_num : ((-210399/100000) : ℝ) ≤ (-210399/100000))
  · exact rankin_window_01_exp_budget

theorem rankin_window_01_remainder_bound (hprime : ReciprocalPrimeInput) (m K : ℕ)
    {z : ℝ} (hz : 100000 ≤ z)
    (hlo : Real.log (95*10^37 : ℝ)/(15/2) ≤ Real.log z)
    (hhi : Real.log z ≤ Real.log (10^41 : ℝ)/(15/2)) :
    (∑ d ∈ primeSetRemainderDivisors oddPrimeUniverse z (z^((77/20) : ℝ)),
      |basicRemainder (oddBoard m K) d|) < ((61/500) : ℝ)*z^((77/20) : ℝ) := by
  have h := (rankin_window_01_remainder_ratio hprime m K hz hlo hhi).trans
    (by norm_num : ((609844003/5000000000) : ℝ) < (61/500))
  exact (div_lt_iff₀ (Real.rpow_pos_of_pos (by linarith : 0 < z) (77/20))).mp h

theorem rankin_window_02_exp_budget : Real.exp ((-63583/31250) : ℝ) ≤ ((326813611/2500000000) : ℝ) := by
  have h := rankin_exp_negative_le_of_rat (t := -((-63583/31250) : ℚ)) (B := ((326813611/2500000000) : ℚ)) (m := 24)
    (by norm_num) (by norm_num) (by decide +kernel)
  norm_num at h ⊢
  exact h

theorem rankin_window_02_remainder_ratio (hprime : ReciprocalPrimeInput) (m K : ℕ)
    {z : ℝ} (hz : 100000 ≤ z)
    (hlo : Real.log (10^41 : ℝ)/(38/5) ≤ Real.log z)
    (hhi : Real.log z ≤ Real.log (10^44 : ℝ)/(38/5)) :
    (∑ d ∈ primeSetRemainderDivisors oddPrimeUniverse z (z^((39/10) : ℝ)),
      |basicRemainder (oddBoard m K) d|)/(z^((39/10) : ℝ)) < ((326813611/2500000000) : ℝ) := by
  have hb0 := rankin_log_endpoint_03_bounds
  have hb1 := rankin_log_endpoint_04_bounds
  have ha0 : Real.log 100000 ≤ Real.log (10^41 : ℝ)/(38/5) := by linarith [rankin_log_cutoff_bounds.2]
  have ha1 : Real.log 100000 ≤ Real.log (10^44 : ℝ)/(38/5) := by linarith [rankin_log_cutoff_bounds.2]
  apply rankin_remainder_ratio_of_endpoint_budgets hprime m K hz (by norm_num) ha0 hlo hhi
  · exact (rankin_endpoint_03_bound ha0 hb0.1 hb0.2).trans (by norm_num : ((-113191/50000) : ℝ) ≤ (-63583/31250))
  · exact (rankin_endpoint_04_bound ha1 hb1.1 hb1.2).trans (by norm_num : ((-63583/31250) : ℝ) ≤ (-63583/31250))
  · exact rankin_window_02_exp_budget

theorem rankin_window_02_remainder_bound (hprime : ReciprocalPrimeInput) (m K : ℕ)
    {z : ℝ} (hz : 100000 ≤ z)
    (hlo : Real.log (10^41 : ℝ)/(38/5) ≤ Real.log z)
    (hhi : Real.log z ≤ Real.log (10^44 : ℝ)/(38/5)) :
    (∑ d ∈ primeSetRemainderDivisors oddPrimeUniverse z (z^((39/10) : ℝ)),
      |basicRemainder (oddBoard m K) d|) < ((131/1000) : ℝ)*z^((39/10) : ℝ) := by
  have h := (rankin_window_02_remainder_ratio hprime m K hz hlo hhi).trans
    (by norm_num : ((326813611/2500000000) : ℝ) < (131/1000))
  exact (div_lt_iff₀ (Real.rpow_pos_of_pos (by linarith : 0 < z) (39/10))).mp h

theorem rankin_window_03_exp_budget : Real.exp ((-1386989/1000000) : ℝ) ≤ ((1249132003/5000000000) : ℝ) := by
  have h := rankin_exp_negative_le_of_rat (t := -((-1386989/1000000) : ℚ)) (B := ((1249132003/5000000000) : ℚ)) (m := 24)
    (by norm_num) (by norm_num) (by decide +kernel)
  norm_num at h ⊢
  exact h

theorem rankin_window_03_remainder_ratio (hprime : ReciprocalPrimeInput) (m K : ℕ)
    {z : ℝ} (hz : 100000 ≤ z)
    (hlo : Real.log (10^44 : ℝ)/(38/5) ≤ Real.log z)
    (hhi : Real.log z ≤ Real.log (10^49 : ℝ)/(38/5)) :
    (∑ d ∈ primeSetRemainderDivisors oddPrimeUniverse z (z^((39/10) : ℝ)),
      |basicRemainder (oddBoard m K) d|)/(z^((39/10) : ℝ)) < ((1249132003/5000000000) : ℝ) := by
  have hb0 := rankin_log_endpoint_05_bounds
  have hb1 := rankin_log_endpoint_06_bounds
  have ha0 : Real.log 100000 ≤ Real.log (10^44 : ℝ)/(38/5) := by linarith [rankin_log_cutoff_bounds.2]
  have ha1 : Real.log 100000 ≤ Real.log (10^49 : ℝ)/(38/5) := by linarith [rankin_log_cutoff_bounds.2]
  apply rankin_remainder_ratio_of_endpoint_budgets hprime m K hz (by norm_num) ha0 hlo hhi
  · exact (rankin_endpoint_05_bound ha0 hb0.1 hb0.2).trans (by norm_num : ((-63583/31250) : ℝ) ≤ (-1386989/1000000))
  · exact (rankin_endpoint_06_bound ha1 hb1.1 hb1.2).trans (by norm_num : ((-1386989/1000000) : ℝ) ≤ (-1386989/1000000))
  · exact rankin_window_03_exp_budget

theorem rankin_window_03_remainder_bound (hprime : ReciprocalPrimeInput) (m K : ℕ)
    {z : ℝ} (hz : 100000 ≤ z)
    (hlo : Real.log (10^44 : ℝ)/(38/5) ≤ Real.log z)
    (hhi : Real.log z ≤ Real.log (10^49 : ℝ)/(38/5)) :
    (∑ d ∈ primeSetRemainderDivisors oddPrimeUniverse z (z^((39/10) : ℝ)),
      |basicRemainder (oddBoard m K) d|) < ((1/4) : ℝ)*z^((39/10) : ℝ) := by
  have h := (rankin_window_03_remainder_ratio hprime m K hz hlo hhi).trans
    (by norm_num : ((1249132003/5000000000) : ℝ) < (1/4))
  exact (div_lt_iff₀ (Real.rpow_pos_of_pos (by linarith : 0 < z) (39/10))).mp h

end Subcubic
