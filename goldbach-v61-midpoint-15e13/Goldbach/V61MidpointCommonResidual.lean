import Goldbach.V61MidpointRung10LinearNear
import Goldbach.V61RichertCommonResidual

/-! A uniform bound for the common-prime charge left after the Richert discount. -/
open scoped BigOperators
namespace Goldbach.MidpointSift.Rung10Extended

open ArithmeticSupports SelbergCounting LogGridDP
open SourcePower.Rung10 SourcePower.Rung10.Budget

noncomputable section

theorem scaled_common_residual_budget (N L : ℕ) {K : ℝ}
    (hN : 0 < N) (hmax : N < 53^3*67^5) (hL : 500000000000 ≤ L)
    (hK₁ : 1 ≤ K) (hK₂ : K ≤ 6/5) :
    (∑ q ∈ commonPrimeWindow N 1 primes.toFinset,
      commonResidualWeight sourceA K q*cappedPrimePowerBound N primes.toFinset L q 1 1) /
      ((L : ℝ)*goldbachDensity N primes.toFinset) ≤ (26/10000 : ℝ) := by
  let Q := commonPrimeWindow N 1 primes.toFinset
  let X := (L : ℝ)*goldbachDensity N primes.toFinset
  let E : ℝ := 1594323/(500000000000*(155003625/1013004019))
  have hK : 0 < K := zero_lt_one.trans_le hK₁
  have hLA : Real.log 431000 ≤ sourceA := by
    unfold sourceA
    rw [fixed_endpoints.2.2]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have hlog1 : 1 ≤ Real.log (11/4 : ℝ) :=
    (Real.le_log_iff_exp_le (by norm_num)).mpr (by linarith only [Real.exp_one_lt_d9])
  have hpow := Real.log_le_log (by positivity : 0 < (11/4 : ℝ)^12)
    (by norm_num : (11/4 : ℝ)^12 ≤ 431000)
  rw [Real.log_pow] at hpow
  norm_num only [Nat.cast_ofNat] at hpow
  have hA : 12 ≤ sourceA := by linarith only [hpow,hlog1,hLA]
  have hA0 : 0 < sourceA := (by norm_num : (0 : ℝ)<12).trans_le hA
  have hlog27 : Real.log (27/10 : ℝ) ≤ 1 :=
    (Real.log_le_iff_le_exp (by norm_num)).mpr (by linarith only [Real.exp_one_gt_d9])
  have htarget := Real.log_le_log (by norm_num : 0 < (480 : ℝ)^5)
    (by norm_num : (480 : ℝ)^5 ≤ (27/10)^5*(431000 : ℝ)^2)
  rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow,Real.log_pow,Real.log_pow] at htarget
  norm_num only [Nat.cast_ofNat] at htarget
  have hcut : Real.log 480-1 ≤ sourceA*(1-K/2) := by
    have hc := mul_le_mul_of_nonneg_left (show (2/5 : ℝ)≤1-K/2 by linarith only [hK₂]) hA0.le
    linarith only [htarget,hlog27,hc,hLA]
  have hroot : (∏ p ∈ primes.toFinset, (1+(nu N p : ℝ)))/X ≤ E := by
    have hD := mul_le_mul (by exact_mod_cast hL : (500000000000 : ℝ)≤L) (density_lower N)
      (by norm_num) (Nat.cast_nonneg L)
    have hX : 0 ≤ X := (core_denominator_pos N L (by omega)).le
    exact (div_le_div_of_nonneg_right (root_mass_upper N) hX).trans
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hD)
  have hcard := common_window_card_seven N hN hmax
  have hconst : (2 : ℝ)/(K*sourceA*480) ≤ 35/100000 := by
    have ha := mul_le_mul hK₁ hA (by norm_num : (0 : ℝ)≤12) hK.le
    have h := mul_le_mul_of_nonneg_right ha (show (0 : ℝ) ≤ 480 by norm_num)
    exact (div_le_div_of_nonneg_left (by norm_num) (by norm_num) h).trans (by norm_num)
  change (∑ q ∈ Q, commonResidualWeight sourceA K q*cappedPrimePowerBound N primes.toFinset L q 1 1)/X ≤ _
  rw [Finset.sum_div]
  calc
    _ ≤ ∑ _q ∈ Q, ((35/100000 : ℝ)+E) := by
      apply Finset.sum_le_sum
      intro q hq
      have hs := commonPrimeWindow_subset N 1 primes.toFinset hq
      have hp := (mem_deletionPrimeWindow.mp hs).2.1
      have h := capped_linear_normalized N L q 1 (fun p hp => (primes_valid p hp).2)
        (by omega) hp.pos 1
      push_cast at h
      simp only [pow_one] at h
      have hw : 0 ≤ commonResidualWeight sourceA K q := commonResidualWeight_nonneg _ _ _
      have h₀ := commonResidualWeight_div_le_of_tangent hA0 hK (x := 480) (by norm_num) hp.pos hcut
      rw [mul_div_assoc]
      refine (mul_le_mul_of_nonneg_left (h.trans (add_le_add_left hroot _)) hw).trans ?_
      rw [mul_add,← div_eq_mul_one_div]
      exact add_le_add (h₀.trans hconst)
        (by simpa only [one_mul] using
          mul_le_mul_of_nonneg_right (commonResidualWeight_le_one sourceA hK q) (by positivity : 0≤E))
    _ = (Q.card : ℝ)*(35/100000+E) := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ _ := (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard : (Q.card : ℝ)≤7)
      (by positivity)).trans (by norm_num [E])

end
end Goldbach.MidpointSift.Rung10Extended