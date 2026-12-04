import Analytic107

namespace TwinBrunSieve.Certificate107
open Certificate76 Certificate90Fourier Certificate92
theorem origin_cost {y C k : ℝ} (hy : 0<y) (hl : 900≤Real.log y)
    (hC : (132032359:ℝ)/10^8≤C) (hcut : k≤3*Real.sqrt y) :
    8*C*y/(Real.log y*(Real.log y+12571/1000)) + k < 8*C*y/(Real.log y*(Real.log y+1257/100)) := by
  let l := Real.log y
  let R := Real.sqrt y
  have hl' : 900≤l := hl
  have hlog : 0<l := by linarith only [hl']
  have hR : 0<R := Real.sqrt_pos.mpr hy
  have hRs : R^2=y := Real.sq_sqrt hy.le
  have he := Real.pow_div_factorial_le_exp (l/2) (show 0≤l/2 by positivity) 8
  have hexp : Real.exp (l/2)=R := by rw [← Real.log_sqrt hy.le, Real.exp_log hR]
  rw [hexp] at he
  norm_num [Nat.factorial] at he
  have hpow := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤900) hl' 5) (show 0≤l^3 by positivity)
  have hr : 2000*l^3≤R := by nlinarith only [he,hpow,pow_pos hlog 3]
  have hp := mul_le_mul (show l+12571/1000≤2*l by linarith only [hl'])
    (show l+1257/100≤2*l by linarith only [hl']) (show 0≤l+1257/100 by positivity) (by positivity : 0≤2*l)
  have hprod : l*(l+12571/1000)*(l+1257/100)≤4*l^3 := by
    nlinarith only [mul_le_mul_of_nonneg_left hp hlog.le]
  have hK : 3*R*(l*(l+12571/1000)*(l+1257/100)) < 8*C*y*(1/1000) := by
    nlinarith only [mul_le_mul_of_nonneg_right hprod (show 0≤3*R by positivity),
      mul_le_mul_of_nonneg_right hr hR.le, hRs, mul_le_mul_of_nonneg_right hC hy.le,hy]
  apply (add_le_add_left hcut _).trans_lt
  change 8*C*y/(l*(l+12571/1000))+3*R < 8*C*y/(l*(l+1257/100))
  have hd1 : 0<l*(l+12571/1000) := by positivity
  have hd2 : 0<l*(l+1257/100) := by positivity
  rw [lt_div_iff₀ hd2,add_mul,div_mul_eq_mul_div,← lt_sub_iff_add_lt,div_lt_iff₀ hd1]
  nlinarith only [mul_lt_mul_of_pos_right hK hlog]

/-- The explicit shift 12.57, uniformly in the real origin including zero. -/
theorem bootstrap_shift_every_origin {x y : ℝ} (hx : 0≤x) (hy : 0<y) (hl : 900≤Real.log y) :
    ((twinPrimeCount (x+y)-twinPrimeCount x:ℕ):ℝ) <
      8*twinConstant*y/(Real.log y*(Real.log y+1257/100)) := by
  change intervalMass x y < countAtShift (1257/100) y
  by_contra! h
  have hQ := cutoff_large hy hl
  have hQ3 : 3≤regularQ y := by linarith only [hQ]
  have hl0 : 0<Real.log y := by linarith
  have hC := twinConstant_pos
  have hz : 0 < intervalMass x y := (show 0<countAtShift (1257/100) y by unfold countAtShift; positivity).trans_le h
  have heq : intervalMass x y = ((twinPrimeInterval x y).card:ℝ) := by rw [intervalMass,twinPrimeCount_difference hx hy.le]
  have hn : (twinPrimeInterval x y).Nonempty := Finset.card_pos.mp (by rw [heq] at hz; exact_mod_cast hz)
  have hs := finite_sifted_bound hy hQ3 hn (integrated_discrepancy hx hy hl h) (finite_cutoff_fraction hx hy hl h)
    (show 0<Real.log y*(Real.log y+12571/1000) by positivity) (finite_denominator codes_total hy hl)
  have hfull := (twin_full_at_most_sifted_add_cutoff (x:=x) hy hQ3).trans (add_le_add_right hs _)
  rw [heq] at h
  exact (not_lt_of_ge h) (hfull.trans_lt (origin_cost hy hl Certificate89.manuscript_constant_interval.1.le (cutoff_le_two_sqrt (by linarith only [finite_length_large hy (by linarith : 250≤Real.log y)]))))

/-- Additional density saved above the preceding 12.378 count bound. -/
theorem density_gap {u C : ℝ} (hu : 900 ≤ u)
    (hC : (132032359 : ℝ)/10^8 ≤ C) :
    16*C/(u*(u+1257/100)) + (39/10)/u^3 ≤ 16*C/(u*(u+6189/500)) := by
  have hp : 0 < u := by linarith
  have h1 : 0 < u+6189/500 := by positivity
  have h2 : 0 < u+1257/100 := by positivity
  have hd := mul_le_mul
    (show u+6189/500 ≤ (127/125)*u by linarith)
    (show u+1257/100 ≤ (127/125)*u by linarith)
    h2.le (show 0 ≤ (127/125)*u by positivity)
  have hx : (39/10)*(127/125 : ℝ)^2 ≤ (384/125)*C := by linarith only [hC]
  have hz : (39/10)*((u+6189/500)*(u+1257/100)) ≤ (384/125)*C*u^2 := by
    nlinarith only [hd,mul_le_mul_of_nonneg_right hx (sq_nonneg u)]
  have eq : 16*C/(u*(u+6189/500))-16*C/(u*(u+1257/100)) =
      (384/125)*C/(u*(u+6189/500)*(u+1257/100)) := by
    field_simp [hp.ne',h1.ne',h2.ne'] <;> ring
  rw [add_comm,← le_sub_iff_add_le,eq]
  apply (div_le_div_iff₀ (pow_pos hp _) (by positivity)).mpr
  nlinarith only [mul_le_mul_of_nonneg_right hz hp.le]
/-- Additional density saving between the explicit 12.8 and 12.57 estimate. -/
theorem large_density_gap {u C : ℝ} (hu : 32768 ≤ u)
    (hC : (132032359 : ℝ)/10^8 ≤ C) :
    16*C/(u*(u+64/5)) + (24/5)/u^3 ≤ 16*C/(u*(u+1257/100)) := by
  have hp : 0 < u := by linarith
  have h1 : 0 < u+1257/100 := by positivity
  have h2 : 0 < u+64/5 := by positivity
  have hd := mul_le_mul
    (show u+1257/100 ≤ (1001/1000)*u by linarith)
    (show u+64/5 ≤ (1001/1000)*u by linarith)
    h2.le (show 0 ≤ (1001/1000)*u by positivity)
  have hx : (24/5)*(1001/1000 : ℝ)^2 ≤ (92/25)*C := by linarith only [hC]
  have hz : (24/5)*((u+1257/100)*(u+64/5)) ≤ (92/25)*C*u^2 := by
    nlinarith only [hd,mul_le_mul_of_nonneg_right hx (sq_nonneg u)]
  have eq : 16*C/(u*(u+1257/100))-16*C/(u*(u+64/5)) =
      (92/25)*C/(u*(u+1257/100)*(u+64/5)) := by
    field_simp [hp.ne',h1.ne',h2.ne'] <;> ring
  rw [add_comm,← le_sub_iff_add_le,eq]
  apply (div_le_div_iff₀ (pow_pos hp _) (by positivity)).mpr
  nlinarith only [mul_le_mul_of_nonneg_right hz hp.le]
end TwinBrunSieve.Certificate107
