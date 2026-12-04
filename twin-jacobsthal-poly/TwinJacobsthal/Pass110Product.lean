import TwinJacobsthal.Pass106Million
import TwinJacobsthal.Pass105VTail
namespace TwinJacobsthal.Pass110
open Goldbach.ArithmeticSupports
noncomputable section

private theorem upper_above_million {z : ℝ} (hz : 1000000≤z) : sieveV z*(Real.log z)^2≤3 := by
  have hl := Real.log_le_log (by norm_num : (0:ℝ)<2^39)
    (show (2:ℝ)^39≤(z-1)^2 by nlinarith only [sq_nonneg (z-1000000),hz])
  rw [Real.log_pow,Real.log_pow] at hl
  norm_num only [Nat.cast_ofNat] at hl
  have hlog : 135/10≤Real.log (z-1) := by linarith only [hl,Real.log_two_gt_d9]
  have ep := (abs_le.mp (Pass100.reciprocal_error (z:=z) (by linarith))).1
  have er := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤61/50) (by norm_num) hlog
  have hM := Pass100Replay.mertensProduct_log_upper_of_prime_error (by linarith : 1<z) ep
  have e1 := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<999999) (show 999999≤z-1 by linarith)
  have harg : -Real.eulerMascheroniConstant+(61/50)/Real.log (z-1)+1/(z-1)≤-(4867/10000:ℝ) := by
    linarith only [er,e1,eulerMascheroniConstant_enclosure_pass34.1]
  have expb : Real.exp (-(4867/10000:ℝ))≤615/1000 := by
    rw [Real.exp_neg,←one_div]; apply (div_le_iff₀ (Real.exp_pos _)).mpr
    have h := Real.sum_le_exp_of_nonneg (x:=(4867/10000:ℝ)) (by norm_num) 7
    norm_num [Finset.sum_range_succ,Nat.factorial] at h; linarith only [h]
  have hMu := hM.trans ((Real.exp_le_exp.mpr harg).trans expb)
  have hr := (Pass99.normalized_twin_large (N:=⌈z⌉₊) (by
    have h := (show (40000:ℝ)≤z by linarith).trans (Nat.le_ceil z)
    exact_mod_cast h)).2
  have hv := (sieveV_log_sq_enclosure (by linarith : 3<z) (le_refl (0:ℝ))
    (mul_nonneg (mertensPartialProduct_pos _).le (Real.log_nonneg (by linarith))) hMu _ (le_refl ⌈z⌉₊)).2
  linarith only [hv,hr]

theorem global_V_upper_three {z : ℝ} (hz : 19≤z) : sieveV z*(Real.log z)^2≤3 ∧ sieveVInclusive z*(Real.log z)^2≤3 := by
  have h : sieveV z*(Real.log z)^2≤3 := by
    by_cases hu : z≤1000000
    · linarith only [(Pass106.vBand19toMillion hz hu).both.1.2]
    exact upper_above_million (le_of_not_ge hu)
  exact ⟨h,((mul_le_mul_of_nonneg_right (sieveVInclusive_bounds z).2 (sq_nonneg _))).trans h⟩

private theorem small_upper {p : ℕ} (hp : p.Prime) (h5 : 5≤p) (hu : p<19) :
    sieveV (p:ℝ)*(Real.log p)^2≤3 := by
  have cases : p=5 ∨ p=7 ∨ p=11 ∨ p=13 ∨ p=17 := by interval_cases p <;> norm_num at *
  rcases cases with rfl|rfl|rfl|rfl|rfl
  · have h := Real.log_le_log (by norm_num : (0:ℝ)<5^10) (by norm_num : (5:ℝ)^10≤2^24)
    rw [Real.log_pow,Real.log_pow] at h
    norm_num only [Nat.cast_ofNat] at h ⊢
    have hl : Real.log 5≤24*694/10000 := by linarith only [h,Real.log_two_lt_d9]
    have hs := pow_le_pow_left₀ (Real.log_nonneg (by norm_num : (1:ℝ)≤5)) hl 2
    norm_num [sieveV,sieveVPartialProduct,Finset.prod_range_succ,sieveVFactorNat] <;> linarith only [hs]
  · have h := Real.log_le_log (by norm_num : (0:ℝ)<7^10) (by norm_num : (7:ℝ)^10≤2^29)
    rw [Real.log_pow,Real.log_pow] at h
    norm_num only [Nat.cast_ofNat] at h ⊢
    have hl : Real.log 7≤29*694/10000 := by linarith only [h,Real.log_two_lt_d9]
    have hs := pow_le_pow_left₀ (Real.log_nonneg (by norm_num : (1:ℝ)≤7)) hl 2
    norm_num [sieveV,sieveVPartialProduct,Finset.prod_range_succ,sieveVFactorNat] <;> linarith only [hs]
  · have h := Real.log_le_log (by norm_num : (0:ℝ)<11^10) (by norm_num : (11:ℝ)^10≤2^35)
    rw [Real.log_pow,Real.log_pow] at h
    norm_num only [Nat.cast_ofNat] at h ⊢
    have hl : Real.log 11≤35*694/10000 := by linarith only [h,Real.log_two_lt_d9]
    have hs := pow_le_pow_left₀ (Real.log_nonneg (by norm_num : (1:ℝ)≤11)) hl 2
    norm_num [sieveV,sieveVPartialProduct,Finset.prod_range_succ,sieveVFactorNat] <;> linarith only [hs]
  · have h := Real.log_le_log (by norm_num : (0:ℝ)<13^10) (by norm_num : (13:ℝ)^10≤2^38)
    rw [Real.log_pow,Real.log_pow] at h
    norm_num only [Nat.cast_ofNat] at h ⊢
    have hl : Real.log 13≤38*694/10000 := by linarith only [h,Real.log_two_lt_d9]
    have hs := pow_le_pow_left₀ (Real.log_nonneg (by norm_num : (1:ℝ)≤13)) hl 2
    norm_num [sieveV,sieveVPartialProduct,Finset.prod_range_succ,sieveVFactorNat] <;> linarith only [hs]
  · have h := Real.log_le_log (by norm_num : (0:ℝ)<17^10) (by norm_num : (17:ℝ)^10≤2^41)
    rw [Real.log_pow,Real.log_pow] at h
    norm_num only [Nat.cast_ofNat] at h ⊢
    have hl : Real.log 17≤41*694/10000 := by linarith only [h,Real.log_two_lt_d9]
    have hs := pow_le_pow_left₀ (Real.log_nonneg (by norm_num : (1:ℝ)≤17)) hl 2
    norm_num [sieveV,sieveVPartialProduct,Finset.prod_range_succ,sieveVFactorNat] <;> linarith only [hs]

theorem prime_product_upper {p : ℕ} (hp : p.Prime) (h5 : 5≤p) :
    sieveV (p:ℝ)*(Real.log p)^2≤3 := by
  by_cases h : p<19
  · exact small_upper hp h5 h
  exact (global_V_upper_three (z:=(p:ℝ)) (by exact_mod_cast (show 19≤p by omega))).1

end
end TwinJacobsthal.Pass110
