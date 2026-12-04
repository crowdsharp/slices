import Count97

namespace TwinBrunSieve.Certificate98
set_option maxHeartbeats 1000000
set_option maxRecDepth 16384
open Certificate76 Certificate90Fourier Certificate92 MeasureTheory Set Filter Topology
open scoped BigOperators
open private log_ten_thousand from Pass90BiasAlgebra
open private entropy_three_eighths from Discrepancy92
/-- Uniform side-interval excess obtained from the all-origin Fourier shift. -/
theorem side_ratio_bound {l s : ℝ} (hl : 630≤l) (hs : 1/10000≤s) (hs1 : s≤1) :
    s*l*(l+1221/100)/((l+Real.log s)*(l+Real.log s+1181/100)) ≤ s+19/10000 := by
  have hs0 : 0<s := by linarith
  have hlog0 := Real.log_nonpos hs0.le hs1
  have hlog : -10≤Real.log s := by
    have h := Real.log_le_log (by norm_num : (0:ℝ)<1/10000) hs
    rw [Real.log_div (by norm_num) (by norm_num),Real.log_one,zero_sub] at h
    linarith only [log_ten_thousand,h]
  have hD : 0<(l+Real.log s)*(l+Real.log s+1181/100) := mul_pos (by linarith) (by linarith)
  have hD' : (l-10)^2 ≤ (l+Real.log s)*(l+Real.log s+1181/100) := by
    rw [pow_two]
    exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have hp : (115/100)*l+3543/800 ≤ (19/10000)*(l-10)^2 := by
    nlinarith only [sq_nonneg (l-630),hl]
  have he := entropy_three_eighths hs0
  have h1 := mul_le_mul_of_nonneg_right hs1 (by linarith only [hl] : 0≤(40/100)*l)
  have h2 := mul_le_mul_of_nonneg_right he (by linarith only [hl] : 0≤2*l+1181/100)
  rw [div_le_iff₀ hD]
  nlinarith only [h1,h2,mul_nonneg hs0.le (sq_nonneg (Real.log s)),hp,hD']

open MeasureTheory Set Certificate76

private theorem side_head {x y s Z : ℝ} (hx : 0 ≤ x) (hy : 0<y) (hl : 630 ≤ Real.log y)
    (hs : 1/10000 ≤ s) (hs1 : s ≤ 1) (hZ : countAtShift (1221/100) y ≤ Z) :
    intervalMass x (s*y)  ≤  (s+19/10000)*Z := by
  let l := Real.log y
  have hs0 : 0<s := by linarith
  have hsub : 600≤Real.log (s*y) := by
    have hslog := Real.log_le_log (by norm_num : (0:ℝ)<1/10000) hs
    rw [Real.log_div (by norm_num) (by norm_num),Real.log_one,zero_sub] at hslog
    rw [Real.log_mul hs0.ne' hy.ne']
    linarith only [hl,hslog,log_ten_thousand]
  have hlarge := finite_length_large (mul_pos hs0 hy) (by linarith : 250≤Real.log (s*y))
  have hu := (Certificate97.bootstrap_shift_every_origin hx (mul_pos hs0 hy) hsub).le
  have hlog := Real.log_pos (show 1<s*y by linarith only [hlarge])
  have hp : 0<l := by dsimp [l]; linarith
  have hC := twinConstant_pos
  have hf : intervalMass x (s*y) ≤ 8*twinConstant*(s*y)/(Real.log (s*y)*(Real.log (s*y)+1181/100)) := hu
  rw [Real.log_mul hs0.ne' hy.ne',add_comm (Real.log s) (Real.log y)] at hf
  have hD : 0<(l+Real.log s)*(l+Real.log s+1181/100) := by
    rw [Real.log_mul hs0.ne' hy.ne'] at hlog
    dsimp only [l]; exact mul_pos (by linarith) (by linarith)
  have hB : 0 ≤ countAtShift (1221/100) y := by unfold countAtShift; positivity
  have hRatio := side_ratio_bound hl hs hs1
  calc
    _  ≤  _ := hf
    _ = (s*l*(l+1221/100)/((l+Real.log s)*(l+Real.log s+1181/100)))*countAtShift (1221/100) y := by
      change 8*twinConstant*(s*y)/((l+Real.log s)*(l+Real.log s+1181/100)) =
        _*(8*twinConstant*y/(l*(l+1221/100)))
      have h' : l+1221/100 ≠ 0 := by positivity
      generalize (l+Real.log s)*(l+Real.log s+1181/100) = den at hD ⊢
      generalize l+1221/100 = a at h' ⊢
      field_simp [hp.ne',h',hD.ne'] <;> ring
    _  ≤  (s+19/10000)*countAtShift (1221/100) y := mul_le_mul_of_nonneg_right hRatio hB
    _  ≤  _ := mul_le_mul_of_nonneg_left hZ (by positivity)

theorem finite_side_excess {x y s Z : ℝ} (hx : 0 ≤ x) (hy : 0<y) (hl : 630 ≤ Real.log y)
    (hs : s∈Icc (0:ℝ) 1) (hZ : countAtShift (1221/100) y ≤ Z) :
    intervalMass x (s*y)  ≤  (s+20/10000)*Z := by
  have hC := twinConstant_pos
  have hlog : 0<Real.log y := by linarith
  have hz : 0 ≤ Z := (show 0  ≤  countAtShift (1221/100) y by unfold countAtShift; positivity).trans hZ
  by_cases h : 1/10000 ≤ s
  · exact (side_head hx hy hl h hs.2 hZ).trans
      (mul_le_mul_of_nonneg_right (by linarith) hz)
  · have hm := Certificate83.count_mono (show x+s*y  ≤  x+(1/10000)*y by
      linarith only [mul_le_mul_of_nonneg_right (le_of_not_ge h) hy.le])
    have hsub : intervalMass x (s*y)  ≤  intervalMass x ((1/10000)*y) :=
      Nat.cast_le.mpr (Nat.sub_le_sub_right hm _)
    apply hsub.trans ((side_head hx hy hl (le_refl (1/10000)) (by norm_num) hZ).trans _)
    exact mul_le_mul_of_nonneg_right (by linarith only [hs.1]) hz

theorem finite_discrepancy {x y : ℝ} (hx : 0 ≤ x) (hy : 0<y) (hl : 630 ≤ Real.log y)
    (hZ : countAtShift (1221/100) y  ≤  intervalMass x y) : twinDiscrepancy x y  ≤  20/10000 := by
  let Z := intervalMass x y
  have hC := twinConstant_pos
  have hlog : 0<Real.log y := by linarith
  have hz : 0<Z := (show 0<countAtShift (1221/100) y by unfold countAtShift; positivity).trans_le hZ
  have hd (t : ℝ) (ht : t∈Ioo (0:ℝ) 1) : |twinShare x y t-t| ≤ 20/10000 := by
    have hs := finite_side_excess hx hy hl ⟨ht.1.le,ht.2.le⟩ hZ
    have hc := finite_side_excess (x:=x+t*y) (by nlinarith only [hx,mul_nonneg ht.1.le hy.le])
      hy hl (s:=1-t) ⟨by linarith only [ht.2],by linarith only [ht.1]⟩ hZ
    have he := intervalMass_add (x:=x) (mul_nonneg ht.1.le hy.le) (mul_nonneg (sub_nonneg.mpr ht.2.le) hy.le)
    rw [show t*y+(1-t)*y=y by ring] at he
    rw [twinShare_eq hx hy ⟨ht.1.le,ht.2.le⟩,abs_le]
    change _ ≤ intervalMass x (t*y)/Z - t ∧ intervalMass x (t*y)/Z -t ≤ _
    constructor
    · rw [le_sub_iff_add_le,le_div_iff₀ hz]
      change Z = _ at he
      change _ ≤ _*Z at hc
      nlinarith only [he,hc]
    · rw [sub_le_iff_le_add,div_le_iff₀ hz]
      change _ ≤ _*Z at hs
      linarith only [hs]
  unfold twinDiscrepancy
  calc
    _  ≤  ∫ _ in Ioo (0:ℝ) 1, (20/10000:ℝ) := by
      apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _) (integrable_const _)
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact hd t ht
    _ = _ := by simp [Real.volume_Ioo]

theorem finite_cutoff_fraction {x y : ℝ} (hx : 0≤x) (hy : 0<y) (hl : 630≤Real.log y)
    (hZ : countAtShift (1221/100) y ≤ intervalMass x y) :
    ((⌊regularQ y⌋₊+1:ℕ):ℝ)/((twinPrimeInterval x y).card:ℝ) ≤ 1/10000 := by
  let l := Real.log y
  let R := Real.sqrt y
  have hR : 0<R := Real.sqrt_pos.mpr hy
  have hRs : R^2=y := Real.sq_sqrt hy.le
  have hl' : 630≤l := hl
  have hl0 : 0<l := by linarith
  have h1 : 1≤y := by linarith only [finite_length_large hy (by linarith : 250≤Real.log y)]
  have hcut := cutoff_le_two_sqrt h1
  have hroot : Real.exp (l/2)=R := by
    rw [← Real.log_sqrt hy.le,Real.exp_log hR]
  have hex := Real.pow_div_factorial_le_exp (l/2) (show 0≤l/2 by positivity) 8
  rw [hroot] at hex
  norm_num [Nat.factorial] at hex
  have hpow := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤630) hl' 6
  have hh := mul_le_mul_of_nonneg_right hpow (sq_nonneg l)
  have hr : 100000*l^2≤R := by nlinarith only [hh,hex,sq_nonneg l]
  have hC := Certificate89.manuscript_constant_interval.1
  have hprod : 30000*R * (l*(l+1221/100)) ≤ 8*twinConstant*y := by
    have hs := mul_le_mul_of_nonneg_right (show l*(l+1221/100)≤2*l^2 by
      nlinarith only [mul_nonneg hl0.le (show 0≤l-1221/100 by linarith)]) hR.le
    have hsr := mul_le_mul_of_nonneg_right hr hR.le
    have hcy := mul_le_mul_of_nonneg_right hC.le hy.le
    nlinarith only [hs,hsr,hRs,hcy,hy.le]
  have hZ' : 30000*R ≤ intervalMass x y := le_trans ((le_div_iff₀ (show 0<l*(l+1221/100) by positivity)).mpr hprod) hZ
  rw [intervalMass,twinPrimeCount_difference hx hy.le] at hZ'
  have hz : 0<((twinPrimeInterval x y).card:ℝ) := by linarith only [hR,hZ']
  rw [div_le_iff₀ hz]
  change _ ≤ 3*R at hcut
  linarith only [hZ',hcut]

end TwinBrunSieve.Certificate98
