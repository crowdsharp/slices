import TwinJacobsthal.Pass110TailKernel
namespace TwinJacobsthal.Pass110
open Pass107 Pass108 Goldbach Goldbach.LogDP Goldbach.ArithmeticSupports
noncomputable section

theorem mass_real {z : ℝ} (hz : 19≤z) :
    (∑ p ∈ roughPrimes ⌈z⌉₊,(2/(p:ℝ))*(Real.log p/Real.log z))≤204/100 := by
  let n := ⌈z⌉₊
  have hzn : z≤(n:ℝ) := Nat.le_ceil z
  have hn : 1<(n:ℝ) := by linarith
  have hzp : 0<z := by linarith
  have hL : 0<Real.log z := Real.log_pos (by linarith)
  have h0 : (8/3:ℝ)≤Real.log z := by
    have h := Real.log_le_log (by norm_num : (0:ℝ)<2^4) (show (2:ℝ)^4≤z by linarith)
    rw [Real.log_pow] at h; norm_num only [Nat.cast_ofNat] at h
    linarith only [h,Real.log_two_gt_d9]
  have inc := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0<(n:ℝ)) hzp)
  rw [Real.log_div (by positivity) hzp.ne'] at inc
  have hu : (n:ℝ)≤z+1 := (Nat.ceil_lt_add_one hzp.le).le
  have hratio : (n:ℝ)/z≤1+1/19 := (div_le_iff₀ hzp).mpr (by linarith only [hu,hz])
  have hlog : Real.log (n:ℝ)≤(102/100)*Real.log z := by linarith only [inc,hratio,h0]
  have eqn (p : ℕ) : (2/(p:ℝ))*(Real.log p/Real.log z)*Real.log z =
      (logTime n p*(2/(p:ℝ)))*Real.log n := by
    unfold logTime
    calc _ = (2/(p:ℝ))*Real.log p := by rw [mul_assoc,div_mul_cancel₀ _ hL.ne']
         _ = _ := by rw [mul_right_comm,div_mul_cancel₀ _ (Real.log_pos hn).ne',mul_comm]
  have he : (∑ p ∈ roughPrimes n,(2/(p:ℝ))*(Real.log p/Real.log z))*Real.log z=meanTime n*Real.log n := by
    unfold meanTime; rw [Finset.sum_mul,Finset.sum_mul]
    exact Finset.sum_congr rfl (fun p _ => eqn p)
  apply le_of_mul_le_mul_right _ hL
  change (∑ p ∈ roughPrimes n,_)*Real.log z≤_
  linarith only [he,mul_le_mul_of_nonneg_right (mean_le_two_all hn) (Real.log_pos hn).le,hlog]

theorem level_eq {p : ℕ} {z : ℝ} (hp : 1<(p:ℝ)) (hz : 0<z) :
    (p:ℝ)^(11*(Real.log z/Real.log p))=z^11 := by
  rw [Real.rpow_def_of_pos (by linarith : 0<(p:ℝ))]
  have E : Real.log p*(11*(Real.log z/Real.log p))=11*Real.log z := by field_simp [(Real.log_pos hp).ne']
  rw [E,show (11:ℝ)*Real.log z=(11:ℕ)*Real.log z by norm_num,Real.exp_nat_mul,Real.exp_log hz]

end
end TwinJacobsthal.Pass110
