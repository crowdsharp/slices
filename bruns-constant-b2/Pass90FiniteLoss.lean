import Pass90FiniteBias
import Pass90FiniteWindow

namespace TwinBrunSieve.Certificate90Fourier
theorem finite_cutoff_fraction {x y : ℝ} (hx : 0≤x) (hy : 0<y) (hl : 270≤Real.log y)
    (hZ : countAtShift (53/5) y ≤ intervalMass x y) :
    ((⌊regularQ y⌋₊+1:ℕ):ℝ)/((twinPrimeInterval x y).card:ℝ) ≤ 1/10000 := by
  let l := Real.log y
  let R := Real.sqrt y
  have hR : 0<R := Real.sqrt_pos.mpr hy
  have hRs : R^2=y := Real.sq_sqrt hy.le
  have hl' : 270≤l := hl
  have hl0 : 0<l := by linarith
  have h1 : 1≤y := by linarith only [finite_length_large hy (by linarith : 250≤Real.log y)]
  have hcut := cutoff_le_two_sqrt h1
  have hroot : Real.exp (l/2)=R := by
    rw [← Real.log_sqrt hy.le,Real.exp_log hR]
  have hex := Real.pow_div_factorial_le_exp (l/2) (show 0≤l/2 by positivity) 8
  rw [hroot] at hex
  norm_num [Nat.factorial] at hex
  have hpow := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤270) hl' 6
  have hh := mul_le_mul_of_nonneg_right hpow (sq_nonneg l)
  have hr : 100000*l^2≤R := by nlinarith only [hh,hex,sq_nonneg l]
  have hC := Certificate89.manuscript_constant_interval.1
  have hprod : 30000*R * (l*(l+53/5)) ≤ 8*twinConstant*y := by
    have hs := mul_le_mul_of_nonneg_right (show l*(l+53/5)≤2*l^2 by
      nlinarith only [mul_nonneg hl0.le (show 0≤l-53/5 by linarith)]) hR.le
    have hsr := mul_le_mul_of_nonneg_right hr hR.le
    have hcy := mul_le_mul_of_nonneg_right hC.le hy.le
    nlinarith only [hs,hsr,hRs,hcy,hy.le]
  have hZ' : 30000*R ≤ intervalMass x y := le_trans ((le_div_iff₀ (show 0<l*(l+53/5) by positivity)).mpr hprod) hZ
  rw [intervalMass,twinPrimeCount_difference hx hy.le] at hZ'
  have hz : 0<((twinPrimeInterval x y).card:ℝ) := by linarith only [hR,hZ']
  rw [div_le_iff₀ hz]
  change _ ≤ 3*R at hcut
  linarith only [hZ',hcut]

theorem finite_loss_bound {x y : ℝ} (hx : 0≤x) (hy : 0<y) (hl : 270≤Real.log y)
    (hZ : countAtShift (53/5) y ≤ intervalMass x y) : finiteLoss x y (regularQ y) ≤ 321/10000 := by
  unfold finiteLoss
  linarith only [finite_discrepancy hx hy hl hZ,finite_cutoff_fraction hx hy hl hZ]
end TwinBrunSieve.Certificate90Fourier
