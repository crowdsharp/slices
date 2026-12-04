import Integrated107

namespace TwinBrunSieve.Certificate107
open Certificate76 Certificate90Fourier
set_option maxHeartbeats 1000000
set_option maxRecDepth 16384

theorem cutoff_large {y : ℝ} (hy : 0<y) (hl : 900≤Real.log y) : 10^23≤regularQ y := by
  have hl0 : 0≤Real.log y := by linarith only [hl]
  have he := Real.pow_div_factorial_le_exp (Real.log y) hl0 30
  rw [Real.exp_log hy] at he
  have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤900) hl 30
  have hsize : 6*10^46≤y := by
    norm_num [Nat.factorial] at he hp
    linarith only [he,hp]
  have hs : 10^23≤Real.sqrt (y/6) := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith only [hsize])
  unfold regularQ
  linarith only [hs]

theorem finite_cutoff_fraction {x y : ℝ} (hx : 0≤x) (hy : 0<y) (hl : 900≤Real.log y)
    (hZ : countAtShift (1257/100) y ≤ intervalMass x y) :
    ((⌊regularQ y⌋₊+1:ℕ):ℝ)/((twinPrimeInterval x y).card:ℝ) ≤ 1/1000000 := by
  let l := Real.log y
  let R := Real.sqrt y
  have hR : 0<R := Real.sqrt_pos.mpr hy
  have hRs : R^2=y := Real.sq_sqrt hy.le
  have hl' : 900≤l := hl
  have hl0 : 0<l := by linarith
  have h1 : 1≤y := by linarith only [finite_length_large hy (by linarith : 250≤Real.log y)]
  have hcut := cutoff_le_two_sqrt h1
  have hroot : Real.exp (l/2)=R := by
    rw [← Real.log_sqrt hy.le,Real.exp_log hR]
  have hex := Real.pow_div_factorial_le_exp (l/2) (show 0≤l/2 by positivity) 8
  rw [hroot] at hex
  norm_num [Nat.factorial] at hex
  have hpow := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤900) hl' 6
  have hh := mul_le_mul_of_nonneg_right hpow (sq_nonneg l)
  have hr : 100000000*l^2≤R := by nlinarith only [hh,hex,sq_nonneg l]
  have hC := Certificate89.manuscript_constant_interval.1
  have hprod : 3000000*R * (l*(l+1257/100)) ≤ 8*twinConstant*y := by
    have hs := mul_le_mul_of_nonneg_right (show l*(l+1257/100)≤2*l^2 by
      nlinarith only [mul_nonneg hl0.le (show 0≤l-1257/100 by linarith)]) hR.le
    have hsr := mul_le_mul_of_nonneg_right hr hR.le
    have hcy := mul_le_mul_of_nonneg_right hC.le hy.le
    nlinarith only [hs,hsr,hRs,hcy,hy.le]
  have hZ' : 3000000*R ≤ intervalMass x y := le_trans ((le_div_iff₀ (show 0<l*(l+1257/100) by positivity)).mpr hprod) hZ
  rw [intervalMass,twinPrimeCount_difference hx hy.le] at hZ'
  have hz : 0<((twinPrimeInterval x y).card:ℝ) := by linarith only [hR,hZ']
  rw [div_le_iff₀ hz]
  change _ ≤ 3*R at hcut
  linarith only [hZ',hcut]

end TwinBrunSieve.Certificate107
