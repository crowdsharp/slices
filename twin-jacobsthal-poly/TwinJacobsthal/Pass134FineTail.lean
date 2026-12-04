import TwinJacobsthal.Pass134SecantGrid

namespace TwinJacobsthal.Pass134
open Goldbach.ArithmeticSupports Pass107 Pass132
noncomputable section
set_option maxHeartbeats 3500000

def fineRatio : ℚ := 17/16

theorem fine_secants_nondecreasing :
    ∀ k : Fin 47, secantQ 48 fineRatio k ≤ secantQ 48 fineRatio (k+1:ℕ) := by
  decide +kernel

theorem fine_secant_sum :
    (∑ k ∈ Finset.range 48, secantQ 48 fineRatio k)*(2/48:ℚ)+secantQ 48 fineRatio 47/500 ≤ 63/4 := by
  decide +kernel

theorem fine_prime_exponential_sum {q : ℕ} (hq : Real.exp 6000 ≤ (q:ℝ)) :
    (∑ p ∈ roughPrimes q, (2/(p:ℝ))*(Real.exp (gridTilt 48 fineRatio*logTime q p)-1)) ≤ 63/4 := by
  have h := prime_secant_grid hq 47 (r:=fineRatio) (by norm_num [fineRatio])
    (by
      intro k hk
      apply div_nonneg _ (by positivity)
      apply mul_nonneg _ (by positivity)
      exact sub_nonneg.mpr (one_le_pow₀ (by norm_num [fineRatio])))
    (fun k hk => fine_secants_nondecreasing ⟨k,hk⟩)
  apply h.trans
  have h' : (((∑ k ∈ Finset.range 48, secantQ 48 fineRatio k)*(2/48:ℚ)+
      secantQ 48 fineRatio 47/500 : ℚ):ℝ) ≤ ((63/4:ℚ):ℝ) := Rat.cast_le.mpr fine_secant_sum
  push_cast at h'
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at h' ⊢
  simpa only [Rat.cast_sum] using h'

theorem fine_tilt_lower : (32/11:ℝ) ≤ gridTilt 48 fineRatio := by
  have h := Real.le_log_one_add_of_nonneg (by norm_num : (0:ℝ) ≤ 1/16)
  norm_num at h
  unfold gridTilt fineRatio
  push_cast
  norm_num
  linarith only [h]

theorem fine_exponential_tail {q : ℕ} (hq : Real.exp 6000 ≤ (q:ℝ)) {u : ℝ} (hu : 0 ≤ u) :
    1-arithmetic q u ≤ Real.exp (63/4-(32/11)*u) := by
  have hq1 : 1 < (q:ℝ) := by linarith [Real.add_one_le_exp (6000:ℝ)]
  have hp : ∀ p ∈ roughPrimes q, 3 ≤ p := by
    intro p hp
    have := (mem_roughPrimes.mp hp).2.1
    omega
  have h := exponential_tail hp (logTime q) (fun p hp => (prime_log_time_bounds hq1 hp).1)
    (a:=gridTilt 48 fineRatio) (by linarith [fine_tilt_lower]) u
  rw [show cdf (roughPrimes q) (logTime q) u=arithmetic q u from cdf_eq_normalized hp hq1 u] at h
  apply h.trans
  apply Real.exp_le_exp.mpr
  linarith only [fine_prime_exponential_sum hq,mul_le_mul_of_nonneg_right fine_tilt_lower hu]

/-- A rational check on the exponent gives a dyadic arithmetic tail certificate. -/
theorem fine_dyadic_tail {q : ℕ} (hq : Real.exp 6000 ≤ (q:ℝ)) {u : ℝ} (hu : 0 ≤ u)
    (bits : ℕ) (hbits : 63/4+(bits:ℝ)*(694/1000) ≤ (32/11)*u) :
    1-arithmetic q u ≤ 1/(2^bits) := by
  have hl : Real.log 2 ≤ 694/1000 := by linarith only [Real.log_two_lt_d9]
  calc
    _ ≤ Real.exp (63/4-(32/11)*u) := fine_exponential_tail hq hu
    _ ≤ Real.exp (-((bits:ℝ)*Real.log 2)) := by
      apply Real.exp_le_exp.mpr
      have hh := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg bits)
      linarith only [hbits,hh]
    _ = _ := by rw [Real.exp_neg,Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2),one_div]

end
end TwinJacobsthal.Pass134
