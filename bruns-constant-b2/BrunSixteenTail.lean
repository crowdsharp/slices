import BrunV44PrefixOnly

open Set MeasureTheory Real Filter Topology
namespace TwinBrunSieve.MasterCoordinator
open Certificate77 Certificate91 Certificate114Brun
open private atStart logModel log_integrable from BrunV44NineRungs
open private block_count from BrunV44PrefixOnly

set_option maxHeartbeats 1500000

private noncomputable abbrev width : ℝ := 10^18/2
private noncomputable abbrev finish : ℝ := 32*width

private noncomputable def correctedPrefix (t : ℝ) := brunPrefix t - (2/finish)*(twinPrimeCount t:ℝ)

private theorem block_budget {a : ℝ} (ha : 3*10^18≤a) (hT : a ≤ finish) :
    correctedPrefix (a+width) ≤ correctedPrefix a + (2/a-2/finish)*2600000000000000 := by
  have ha0 : 0<a := lt_of_lt_of_le (by norm_num) ha
  have hs := prefix_increment ha0 (by norm_num [width] : 0 ≤ width)
  have hk : 0 ≤ 2/a-2/finish := sub_nonneg.mpr (div_le_div_of_nonneg_left (by norm_num) ha0 hT)
  have hc := mul_le_mul_of_nonneg_left (block_count ha) hk
  unfold correctedPrefix
  linarith only [hs,hc]

-- Each term retains the same Abel endpoint correction at 16 × 10¹⁸.
private theorem blocks_from_four : correctedPrefix finish ≤ correctedPrefix x0 + (49414033175197:ℝ)/6942478504500000 := by
  have s8 := block_budget (a:=8*width) (by norm_num [width]) (by norm_num [width,finish])
  have s9 := block_budget (a:=9*width) (by norm_num [width]) (by norm_num [width,finish])
  have s10 := block_budget (a:=10*width) (by norm_num [width]) (by norm_num [width,finish])
  have s11 := block_budget (a:=11*width) (by norm_num [width]) (by norm_num [width,finish])
  have s12 := block_budget (a:=12*width) (by norm_num [width]) (by norm_num [width,finish])
  have s13 := block_budget (a:=13*width) (by norm_num [width]) (by norm_num [width,finish])
  have s14 := block_budget (a:=14*width) (by norm_num [width]) (by norm_num [width,finish])
  have s15 := block_budget (a:=15*width) (by norm_num [width]) (by norm_num [width,finish])
  have s16 := block_budget (a:=16*width) (by norm_num [width]) (by norm_num [width,finish])
  have s17 := block_budget (a:=17*width) (by norm_num [width]) (by norm_num [width,finish])
  have s18 := block_budget (a:=18*width) (by norm_num [width]) (by norm_num [width,finish])
  have s19 := block_budget (a:=19*width) (by norm_num [width]) (by norm_num [width,finish])
  have s20 := block_budget (a:=20*width) (by norm_num [width]) (by norm_num [width,finish])
  have s21 := block_budget (a:=21*width) (by norm_num [width]) (by norm_num [width,finish])
  have s22 := block_budget (a:=22*width) (by norm_num [width]) (by norm_num [width,finish])
  have s23 := block_budget (a:=23*width) (by norm_num [width]) (by norm_num [width,finish])
  have s24 := block_budget (a:=24*width) (by norm_num [width]) (by norm_num [width,finish])
  have s25 := block_budget (a:=25*width) (by norm_num [width]) (by norm_num [width,finish])
  have s26 := block_budget (a:=26*width) (by norm_num [width]) (by norm_num [width,finish])
  have s27 := block_budget (a:=27*width) (by norm_num [width]) (by norm_num [width,finish])
  have s28 := block_budget (a:=28*width) (by norm_num [width]) (by norm_num [width,finish])
  have s29 := block_budget (a:=29*width) (by norm_num [width]) (by norm_num [width,finish])
  have s30 := block_budget (a:=30*width) (by norm_num [width]) (by norm_num [width,finish])
  have s31 := block_budget (a:=31*width) (by norm_num [width]) (by norm_num [width,finish])
  norm_num [width,finish,x0] at s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24 s25 s26 s27 s28 s29 s30 s31 ⊢
  linarith only [s8,s9,s10,s11,s12,s13,s14,s15,s16,s17,s18,s19,s20,s21,s22,s23,s24,s25,s26,s27,s28,s29,s30,s31]

private theorem floor_on_segment {u v m : ℝ} (hl : Real.log x0 ≤ u) (hu : u ≤ v)
    (hv : 0≤v) (hm : 0≤m) (hnum : m*(v*(v+9753984/10^6)) ≤ 16*(132032356/10^8)) :
    m ≤ densityV44 twinConstant u := by
  have h := atStart.trans hl
  change 214/5 ≤ u at h
  have hp : 0<u := by linarith
  have hs := shiftV44_start h
  have ht := shiftV44_upper hp
  have hs' : shiftV44 u ≤ 9753984/10^6 := by
    linarith [div_nonneg (by norm_num : (0:ℝ)≤5300767/1000000) hp.le]
  have hd := mul_le_mul hu (add_le_add hu hs') (show 0≤u+shiftV44 u by linarith) hv
  unfold densityV44
  apply (le_div_iff₀ (mul_pos hp (by linarith))).mpr
  have hc := Certificate89.manuscript_constant_interval.1
  linarith only [hnum, mul_le_mul_of_nonneg_left hd hm, hc]

private theorem log_segment {a b v m : ℝ} (ha : x0≤a) (hab : a≤b)
    (hv : 0≤v) (hm : 0≤m) (hu : Real.log b≤v)
    (hnum : m*(v*(v+9753984/10^6)) ≤ 16*(132032356/10^8)) :
    (Real.log b-Real.log a)*m ≤ ∫ t in a..b, logModel t := by
  have hx : 0<x0 := by norm_num [x0]
  have hp := hx.trans_le ha
  have hla := Real.log_le_log hx ha
  have hlb := Real.log_le_log hp hab
  have hsub : (∫ t in a..b, logModel t) =
      ∫ u in Real.log a..Real.log b, densityV44 twinConstant u := by
    apply intervalIntegral.integral_comp_mul_deriv' (f:=Real.log) (f':=fun t => t⁻¹)
      (g:=densityV44 twinConstant) (fun t ht => Real.hasDerivAt_log (hp.trans_le ((uIcc_of_le hab) ▸ ht).1).ne')
      (continuousOn_id.inv₀ (fun t ht => (hp.trans_le ((uIcc_of_le hab) ▸ ht).1).ne'))
    apply (densityV44_continuousOn _).mono
    rintro _ ⟨t,ht,rfl⟩
    exact atStart.trans (hla.trans (Real.log_le_log hp ((uIcc_of_le hab) ▸ ht).1))
  have h := intervalIntegral.integral_mono_on hlb
    (intervalIntegrable_const (c:=m)) (densityV44_integrable_interval _ (atStart.trans hla) hlb)
    (fun u hu' => floor_on_segment (hla.trans hu'.1) (hu'.2.trans hu) hv hm hnum)
  rwa [intervalIntegral.integral_const,smul_eq_mul,←hsub] at h

private theorem saved_segments :
    (693147/1000000)*(910/100000+884/100000:ℝ) ≤ ∫ t in x0..finish, logModel t := by
  let mid := (8*10^18:ℝ)
  have hx : 0<x0 := by norm_num [x0]
  have hm : 0<mid := by norm_num [mid]
  have hlm : Real.log mid = Real.log 2+Real.log x0 := by
    rw [← Real.log_mul (by norm_num) hx.ne']; congr 1 <;> norm_num [mid,x0]
  have hlf : Real.log finish = Real.log 2+Real.log mid := by
    rw [← Real.log_mul (by norm_num) hm.ne']; congr 1 <;> norm_num [mid,width,finish]
  have hl : Real.log x0 ≤ 42832827/1000000 := by
    rw [show x0 = (2:ℝ)^2*10^18 by norm_num [x0], Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow]
    push_cast
    linarith only [Real.log_two_lt_d9,Certificate114Counts.log_ten_enclosure.2]
  have hxm : x0≤mid := by norm_num [x0,mid]
  have hmf : mid≤finish := by norm_num [mid,width,finish]
  have s1 := log_segment (a:=x0) (b:=mid) (v:=43527/1000) (m:=910/100000)
    le_rfl hxm (by norm_num) (by norm_num) (by rw [hlm]; linarith only [hl,Real.log_two_lt_d9]) (by norm_num)
  have s2 := log_segment (a:=mid) (b:=finish) (v:=44220/1000) (m:=884/100000)
    hxm hmf (by norm_num) (by norm_num) (by rw [hlf,hlm]; linarith only [hl,Real.log_two_lt_d9]) (by norm_num)
  have j := intervalIntegral.integral_add_adjacent_intervals
    (log_integrable hx hxm atStart) (log_integrable hm hmf (atStart.trans (Real.log_le_log hx hxm)))
  rw [←j]
  apply le_trans _ (add_le_add s1 s2)
  rw [hlf,hlm]
  linarith only [Real.log_two_gt_d9]

end TwinBrunSieve.MasterCoordinator
