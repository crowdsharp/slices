import TwinJacobsthal.Stage1StratumReciprocal
import TwinJacobsthal.Pass208VTail

namespace TwinJacobsthal.Stage1

open Pass100Replay
noncomputable section

/-- Absolute bounds for the seed and the final remainder/main ratio.
The same rational Mertens slack is used on both sides before squaring. -/
theorem absolute_density_at_height {H z : ℝ} (hH : 21 ≤ H) (hz : Real.exp H ≤ z) :
    let slack := (84401/10^6:ℝ)/(H-1)+1/10^9
    (249727/100000:ℝ)*(1-slack)^2 ≤ sieveV z*(Real.log z)^2 ∧
      sieveV z*(Real.log z)^2 ≤ (249732/100000:ℝ)/(1-slack)^2 := by
  let d : ℝ := (84401/10^6)/(H-1)+1/10^9
  change (249727/100000:ℝ)*(1-d)^2 ≤ _ ∧ _ ≤ (249732/100000:ℝ)/(1-d)^2
  have hExp : (1000000002:ℝ) ≤ Real.exp H := by
    have h := Real.sum_le_exp_of_nonneg (x:=(21:ℝ)) (by norm_num) 26
    norm_num [Finset.sum_range_succ,Nat.factorial] at h
    exact (show (1000000002:ℝ) ≤ Real.exp 21 by linarith only [h]).trans (Real.exp_le_exp.mpr hH)
  have hz3 : 3 < z := by linarith only [hz,hExp]
  have hz1 : 1 < z := by linarith only [hz3]
  have hd₀ : 0 ≤ d := by
    have : 0 < H-1 := by linarith
    dsimp only [d]
    positivity
  have hd₁ : d < 1 := by
    have h := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 84401/10^6)
      (by norm_num : (0:ℝ) < 20) (show (20:ℝ) ≤ H-1 by linarith)
    dsimp [d]
    linarith only [h]
  have hsmall : 1/(z-1) ≤ (1/10^9:ℝ) :=
    one_div_le_one_div_of_le (by norm_num) (by linarith only [hz,hExp])
  have hE := abs_le.mp (reciprocal_error_at_height hH hz)
  have hlo := mertensProduct_log_lower_of_prime_error (η:=d) hz1 (by dsimp [d]; linarith only [hE.2])
  have hhi := mertensProduct_log_upper_of_prime_error hz1 hE.1
  have hhi' : mertensProduct z*Real.log z ≤ Real.exp (-Real.eulerMascheroniConstant+d) :=
    hhi.trans (Real.exp_le_exp.mpr (by dsimp [d]; linarith only [hsmall]))
  have hV := sieveV_log_sq_enclosure hz3 (Real.exp_pos _).le hlo hhi' _ (le_refl ⌈z⌉₊)
  have htw := (Pass99.normalized_twin_large (N:=⌈z⌉₊) (by
    exact_mod_cast (show (40000:ℝ) ≤ z by linarith only [hz,hExp]).trans (Nat.le_ceil z))).2
  have hl : 1-d ≤ Real.exp (-d) := by linarith only [Real.add_one_le_exp (-d)]
  have hu := Real.exp_bound_div_one_sub_of_interval hd₀ hd₁
  have hGlo : (2*157618371465308/10^15:ℝ) ≤ Real.exp (-2*Real.eulerMascheroniConstant) := by
    linarith only [Pass103.initial_coefficient.1]
  have hGhi : Real.exp (-2*Real.eulerMascheroniConstant) ≤ (2*157618380221886/10^15:ℝ) := by
    linarith only [Pass103.initial_coefficient.2]
  have hsq (r : ℝ) : Real.exp (-Real.eulerMascheroniConstant+r)^2 =
      Real.exp (-2*Real.eulerMascheroniConstant)*(Real.exp r)^2 := by
    rw [Real.exp_add, mul_pow, pow_two (Real.exp (-Real.eulerMascheroniConstant)), ← Real.exp_add]
    congr 2
    ring
  have hVlo := hV.1
  have hVhi := hV.2
  rw [sub_eq_add_neg,hsq] at hVlo
  rw [hsq] at hVhi
  constructor
  · refine le_trans ?_ hVlo
    calc
      _ ≤ (12*(6601584/10000000)*(2*157618371465308/10^15))*(1-d)^2 :=
        mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
      _ ≤ (12*twinPrimeConstant*Real.exp (-2*Real.eulerMascheroniConstant))*(Real.exp (-d))^2 := by
        have ht := mul_le_mul_of_nonneg_left Pass100.twin_constant_lower (by norm_num : (0:ℝ) ≤ 12)
        exact mul_le_mul (mul_le_mul ht hGlo (by norm_num) (by positivity))
          (pow_le_pow_left₀ (by linarith) hl 2) (sq_nonneg _) (by positivity)
      _ = _ := by ring
  · refine le_trans hVhi ?_
    have hC := mul_le_mul htw hGhi (Real.exp_pos _).le (by norm_num)
    calc
      _ = 12*(twinPrimePartialProduct ⌈z⌉₊*Real.exp (-2*Real.eulerMascheroniConstant))*(Real.exp d)^2 := by ring
      _ ≤ 12*((66016325/100000000:ℝ)*(2*157618380221886/10^15))*(1/(1-d))^2 := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left hC (by norm_num))
          (pow_le_pow_left₀ (Real.exp_pos _).le hu 2) (sq_nonneg _) (by norm_num)
      _ ≤ _ := by
        rw [div_pow,one_pow,← mul_div_assoc]
        exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)

end
end TwinJacobsthal.Stage1
