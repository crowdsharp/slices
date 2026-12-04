import FourierDensity91

namespace TwinBrunSieve.Certificate91
theorem origin_cost {y C k : ℝ} (hy : 0<y) (hl : 270≤Real.log y)
    (hC : (132032359:ℝ)/10^8≤C) (hcut : k≤3*Real.sqrt y) :
    8*C*y/(Real.log y*(Real.log y+1061/100)) + k < 8*C*y/(Real.log y*(Real.log y+53/5)) := by
  let l := Real.log y
  let R := Real.sqrt y
  have hl' : 270≤l := hl
  have hlog : 0<l := by linarith only [hl']
  have hR : 0<R := Real.sqrt_pos.mpr hy
  have hRs : R^2=y := Real.sq_sqrt hy.le
  have he := Real.pow_div_factorial_le_exp (l/2) (show 0≤l/2 by positivity) 8
  have hexp : Real.exp (l/2)=R := by rw [← Real.log_sqrt hy.le, Real.exp_log hR]
  rw [hexp] at he
  norm_num [Nat.factorial] at he
  have hpow := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤270) hl' 5) (show 0≤l^3 by positivity)
  have hr : 200*l^3≤R := by nlinarith only [he,hpow,pow_pos hlog 3]
  have hp := mul_le_mul (show l+1061/100≤2*l by linarith only [hl'])
    (show l+53/5≤2*l by linarith only [hl']) (show 0≤l+53/5 by positivity) (by positivity : 0≤2*l)
  have hprod : l*(l+1061/100)*(l+53/5)≤4*l^3 := by
    nlinarith only [mul_le_mul_of_nonneg_left hp hlog.le]
  have hK : 3*R*(l*(l+1061/100)*(l+53/5)) < 8*C*y*(1/100) := by
    nlinarith only [mul_le_mul_of_nonneg_right hprod (show 0≤3*R by positivity),
      mul_le_mul_of_nonneg_right hr hR.le, hRs, mul_le_mul_of_nonneg_right hC hy.le,hy]
  apply (add_le_add_left hcut _).trans_lt
  change 8*C*y/(l*(l+1061/100))+3*R < 8*C*y/(l*(l+53/5))
  have hd1 : 0<l*(l+1061/100) := by positivity
  have hd2 : 0<l*(l+53/5) := by positivity
  rw [lt_div_iff₀ hd2,add_mul,div_mul_eq_mul_div,← lt_sub_iff_add_lt,div_lt_iff₀ hd1]
  nlinarith only [mul_lt_mul_of_pos_right hK hlog]

end TwinBrunSieve.Certificate91
