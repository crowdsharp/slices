import BrunFourier91
import BinsData92

namespace TwinBrunSieve.Certificate92
set_option maxHeartbeats 500000
set_option maxRecDepth 16384
open Certificate76 Certificate90Fourier MeasureTheory Set Filter Topology
open scoped BigOperators
open private log_ten_thousand from Pass90BiasAlgebra
open private square_loss from Pass90AngularWindow

private theorem entropy_three_eighths {s : ℝ} (hs : 0<s) : -s*Real.log s≤3/8 := by
  have h := Real.add_one_le_exp (-Real.log s-1)
  rw [Real.exp_sub,Real.exp_neg,Real.exp_log hs] at h
  have h2 := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ)≤1) 4
  norm_num [Finset.sum_range_succ,Nat.factorial] at h2
  have hh := mul_le_mul_of_nonneg_right h hs.le
  have he : s⁻¹/Real.exp 1*s=(Real.exp 1)⁻¹ := by field_simp [hs.ne']
  rw [he] at hh
  have hu : (Real.exp 1)⁻¹≤3/8 := by
    rw [inv_eq_one_div,div_le_iff₀ (Real.exp_pos 1)]
    linarith only [h2]
  linarith only [hh,hu]

/-- Uniform side-interval excess obtained from the all-origin Fourier shift. -/
theorem side_ratio_bound {l s : ℝ} (hl : 440≤l) (hs : 1/10000≤s) (hs1 : s≤1) :
    s*l*(l+227/20)/((l+Real.log s)*(l+Real.log s+53/5)) ≤ s+36/10000 := by
  have hs0 : 0<s := by linarith
  have hlog0 := Real.log_nonpos hs0.le hs1
  have hlog : -10≤Real.log s := by
    have h := Real.log_le_log (by norm_num : (0:ℝ)<1/10000) hs
    rw [Real.log_div (by norm_num) (by norm_num),Real.log_one,zero_sub] at h
    linarith only [log_ten_thousand,h]
  have hD : 0<(l+Real.log s)*(l+Real.log s+53/5) := mul_pos (by linarith) (by linarith)
  have hD' : (l-10)^2 ≤ (l+Real.log s)*(l+Real.log s+53/5) := by
    rw [pow_two]
    exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have hp : (3/2)*l+159/40 ≤ (36/10000)*(l-10)^2 := by
    nlinarith only [sq_nonneg (l-440),hl]
  have he := entropy_three_eighths hs0
  have h1 := mul_le_mul_of_nonneg_right hs1 (by linarith only [hl] : 0≤(3/4)*l)
  have h2 := mul_le_mul_of_nonneg_right he (by linarith only [hl] : 0≤2*l+53/5)
  rw [div_le_iff₀ hD]
  nlinarith only [h1,h2,mul_nonneg hs0.le (sq_nonneg (Real.log s)),hp,hD']

open MeasureTheory Set Certificate76

private theorem side_head {x y s Z : ℝ} (hx : 0 ≤ x) (hy : 0<y) (hl : 440 ≤ Real.log y)
    (hs : 1/10000 ≤ s) (hs1 : s ≤ 1) (hZ : countAtShift (227/20) y ≤ Z) :
    intervalMass x (s*y)  ≤  (s+36/10000)*Z := by
  let l := Real.log y
  have hs0 : 0<s := by linarith
  have hsub : 270≤Real.log (s*y) := by
    have hslog := Real.log_le_log (by norm_num : (0:ℝ)<1/10000) hs
    rw [Real.log_div (by norm_num) (by norm_num),Real.log_one,zero_sub] at hslog
    rw [Real.log_mul hs0.ne' hy.ne']
    linarith only [hl,hslog,log_ten_thousand]
  have hlarge := finite_length_large (mul_pos hs0 hy) (by linarith : 250≤Real.log (s*y))
  have hu := (Certificate91.finite_fourier_shift_every_origin hx (mul_pos hs0 hy) hsub).le
  have hlog := Real.log_pos (show 1<s*y by linarith only [hlarge])
  have hp : 0<l := by dsimp [l]; linarith
  have hC := twinConstant_pos
  have hf : intervalMass x (s*y) ≤ 8*twinConstant*(s*y)/(Real.log (s*y)*(Real.log (s*y)+53/5)) := hu
  rw [Real.log_mul hs0.ne' hy.ne',add_comm (Real.log s) (Real.log y)] at hf
  have hD : 0<(l+Real.log s)*(l+Real.log s+53/5) := by
    rw [Real.log_mul hs0.ne' hy.ne'] at hlog
    dsimp only [l]; exact mul_pos (by linarith) (by linarith)
  have hB : 0 ≤ countAtShift (227/20) y := by unfold countAtShift; positivity
  have hRatio := side_ratio_bound hl hs hs1
  calc
    _  ≤  _ := hf
    _ = (s*l*(l+227/20)/((l+Real.log s)*(l+Real.log s+53/5)))*countAtShift (227/20) y := by
      change 8*twinConstant*(s*y)/((l+Real.log s)*(l+Real.log s+53/5)) =
        _*(8*twinConstant*y/(l*(l+227/20)))
      have h' : l+227/20 ≠ 0 := by positivity
      generalize (l+Real.log s)*(l+Real.log s+53/5) = den at hD ⊢
      generalize l+227/20 = a at h' ⊢
      field_simp [hp.ne',h',hD.ne'] <;> ring
    _  ≤  (s+36/10000)*countAtShift (227/20) y := mul_le_mul_of_nonneg_right hRatio hB
    _  ≤  _ := mul_le_mul_of_nonneg_left hZ (by positivity)

theorem finite_side_excess {x y s Z : ℝ} (hx : 0 ≤ x) (hy : 0<y) (hl : 440 ≤ Real.log y)
    (hs : s∈Icc (0:ℝ) 1) (hZ : countAtShift (227/20) y ≤ Z) :
    intervalMass x (s*y)  ≤  (s+37/10000)*Z := by
  have hC := twinConstant_pos
  have hlog : 0<Real.log y := by linarith
  have hz : 0 ≤ Z := (show 0  ≤  countAtShift (227/20) y by unfold countAtShift; positivity).trans hZ
  by_cases h : 1/10000 ≤ s
  · exact (side_head hx hy hl h hs.2 hZ).trans
      (mul_le_mul_of_nonneg_right (by linarith) hz)
  · have hm := Certificate83.count_mono (show x+s*y  ≤  x+(1/10000)*y by
      linarith only [mul_le_mul_of_nonneg_right (le_of_not_ge h) hy.le])
    have hsub : intervalMass x (s*y)  ≤  intervalMass x ((1/10000)*y) :=
      Nat.cast_le.mpr (Nat.sub_le_sub_right hm _)
    apply hsub.trans ((side_head hx hy hl (le_refl (1/10000)) (by norm_num) hZ).trans _)
    exact mul_le_mul_of_nonneg_right (by linarith only [hs.1]) hz

theorem finite_discrepancy {x y : ℝ} (hx : 0 ≤ x) (hy : 0<y) (hl : 440 ≤ Real.log y)
    (hZ : countAtShift (227/20) y  ≤  intervalMass x y) : twinDiscrepancy x y  ≤  37/10000 := by
  let Z := intervalMass x y
  have hC := twinConstant_pos
  have hlog : 0<Real.log y := by linarith
  have hz : 0<Z := (show 0<countAtShift (227/20) y by unfold countAtShift; positivity).trans_le hZ
  have hd (t : ℝ) (ht : t∈Ioo (0:ℝ) 1) : |twinShare x y t-t| ≤ 37/10000 := by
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
    _  ≤  ∫ _ in Ioo (0:ℝ) 1, (37/10000:ℝ) := by
      apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _) (integrable_const _)
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact hd t ht
    _ = _ := by simp [Real.volume_Ioo]

noncomputable def finiteLoss (x y Q : ℝ) := 5*twinDiscrepancy x y +
  ((⌊Q⌋₊+1:ℕ):ℝ)/((twinPrimeInterval x y).card:ℝ)

theorem finite_cutoff_fraction {x y : ℝ} (hx : 0≤x) (hy : 0<y) (hl : 440≤Real.log y)
    (hZ : countAtShift (227/20) y ≤ intervalMass x y) :
    ((⌊regularQ y⌋₊+1:ℕ):ℝ)/((twinPrimeInterval x y).card:ℝ) ≤ 1/10000 := by
  let l := Real.log y
  let R := Real.sqrt y
  have hR : 0<R := Real.sqrt_pos.mpr hy
  have hRs : R^2=y := Real.sq_sqrt hy.le
  have hl' : 440≤l := hl
  have hl0 : 0<l := by linarith
  have h1 : 1≤y := by linarith only [finite_length_large hy (by linarith : 250≤Real.log y)]
  have hcut := cutoff_le_two_sqrt h1
  have hroot : Real.exp (l/2)=R := by
    rw [← Real.log_sqrt hy.le,Real.exp_log hR]
  have hex := Real.pow_div_factorial_le_exp (l/2) (show 0≤l/2 by positivity) 8
  rw [hroot] at hex
  norm_num [Nat.factorial] at hex
  have hpow := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤440) hl' 6
  have hh := mul_le_mul_of_nonneg_right hpow (sq_nonneg l)
  have hr : 100000*l^2≤R := by nlinarith only [hh,hex,sq_nonneg l]
  have hC := Certificate89.manuscript_constant_interval.1
  have hprod : 30000*R * (l*(l+227/20)) ≤ 8*twinConstant*y := by
    have hs := mul_le_mul_of_nonneg_right (show l*(l+227/20)≤2*l^2 by
      nlinarith only [mul_nonneg hl0.le (show 0≤l-227/20 by linarith)]) hR.le
    have hsr := mul_le_mul_of_nonneg_right hr hR.le
    have hcy := mul_le_mul_of_nonneg_right hC.le hy.le
    nlinarith only [hs,hsr,hRs,hcy,hy.le]
  have hZ' : 30000*R ≤ intervalMass x y := le_trans ((le_div_iff₀ (show 0<l*(l+227/20) by positivity)).mpr hprod) hZ
  rw [intervalMass,twinPrimeCount_difference hx hy.le] at hZ'
  have hz : 0<((twinPrimeInterval x y).card:ℝ) := by linarith only [hR,hZ']
  rw [div_le_iff₀ hz]
  change _ ≤ 3*R at hcut
  linarith only [hZ',hcut]

theorem finite_loss_bound {x y : ℝ} (hx : 0≤x) (hy : 0<y) (hl : 440≤Real.log y)
    (hZ : countAtShift (227/20) y ≤ intervalMass x y) : finiteLoss x y (regularQ y) ≤ 186/10000 := by
  unfold finiteLoss
  linarith only [finite_discrepancy hx hy hl hZ,finite_cutoff_fraction hx hy hl hZ]

open MeasureTheory Set
open private square_loss from Pass90AngularWindow

theorem finite_angular_energy_at {x y Q w : ℝ} (hy : 0<y) (hQ : 3≤Q) (hn : (twinPrimeInterval x y).Nonempty)
    (hw : |w|≤5) :
    ((twinPrimeInterval x y).card:ℝ)^2 * (‖uniformPeak w‖^2-2*finiteLoss x y Q)
      ≤ realEnergy (centers x y Q) (w/angularScale y) := by
  let Z := ((twinPrimeInterval x y).card:ℝ)
  let P := ‖sieveFourierPolynomial (centers x y Q) (fun _ => 1) ((w/angularScale y:ℝ):AddCircle (1:ℝ))‖
  have hZ : 0<Z := by dsimp [Z]; exact_mod_cast (Finset.card_pos.mpr hn)
  have hu := sifted_peak_lower hy hQ hn (w/angularScale y)
  have he : 2*Real.pi*(w/angularScale y)*y/6=w := by
    unfold angularScale; field_simp [Real.pi_ne_zero,hy.ne']; ring
  dsimp only at hu
  rw [he] at hu
  have hd : 0≤twinDiscrepancy x y := integral_nonneg fun _ => abs_nonneg _
  have hl : 0≤finiteLoss x y Q := add_nonneg (mul_nonneg (by norm_num) hd) (div_nonneg (Nat.cast_nonneg _) hZ.le)
  have hb : ‖uniformPeak w‖-finiteLoss x y Q ≤ P/Z := by
    apply (le_div_iff₀ hZ).mpr
    have hk := mul_le_mul_of_nonneg_right hw hd
    have hi := mul_le_mul_of_nonneg_left hk hZ.le
    change Z*(‖uniformPeak w‖-|w| * twinDiscrepancy x y) - _ ≤ P at hu
    unfold finiteLoss
    change (‖uniformPeak w‖-(5*twinDiscrepancy x y + _/Z))*Z ≤ P
    rw [sub_mul,add_mul,div_mul_cancel₀ _ hZ.ne']
    linarith only [hu,hi]
  have sq := square_loss (norm_nonneg _) (uniformPeak_norm_le_one w) (div_nonneg (norm_nonneg _) hZ.le) hl hb
  rw [div_pow,le_div_iff₀ (sq_pos_of_pos hZ)] at sq
  exact (mul_comm _ _).le.trans sq

/-- Lower energy for the actual mod-six centers on a fixed angular frequency subinterval. -/
theorem finite_window_lower {x y Q r b : ℝ} (hy : 0<y) (hQ : 3≤Q) (hn : (twinPrimeInterval x y).Nonempty)
    (hb : 0≤b) (hb4 : b≤5) (hfit : b/angularScale y≤r) (hr : r≤1/2) :
    ((twinPrimeInterval x y).card:ℝ)^2/(Real.pi*(y/6)) * (peakPrimitive b - 2*b*finiteLoss x y Q)
      ≤ originEnergy (centers x y Q) r := by
  let Z := ((twinPrimeInterval x y).card:ℝ)
  let L := finiteLoss x y Q
  let c := angularScale y
  have hc : 0<c := by dsimp [c,angularScale]; positivity
  have hi := truncated_half_arc (div_nonneg hb hc.le) hfit hr (centers x y Q)
  have ht := intervalIntegral.integral_mono_on (μ:=volume) hb
    (f:=fun w => Z^2*(‖uniformPeak w‖^2-2*L))
    (g:=fun w => realEnergy (centers x y Q) (w/c))
    ((continuous_const.mul ((uniformPeak_continuous.norm.pow 2).sub continuous_const)).intervalIntegrable _ _)
    (((realEnergy_continuous _).comp (continuous_id.div_const c)).intervalIntegrable _ _)
    (fun w hw => finite_angular_energy_at hy hQ hn (by rw [abs_of_nonneg hw.1]; exact hw.2.trans hb4))
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub
    ((uniformPeak_continuous.norm.pow 2).intervalIntegrable _ _) (intervalIntegrable_const),
    intervalIntegral.integral_const,sub_zero,smul_eq_mul,intervalIntegral.integral_comp_div _ hc.ne'] at ht
  have hp := peakPrimitive_lower hb (by linarith : b≤16)
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hb] at hp
  simp only [zero_div, smul_eq_mul] at ht
  have hle : Z^2*(peakPrimitive b-2*b*L) ≤ c*(∫ u in (0:ℝ)..b/c, realEnergy (centers x y Q) u) := by
    apply le_trans _ ht
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg Z)
    linarith only [hp]
  apply le_trans _ hi
  have hle' := (div_le_iff₀ hc).mpr (by simpa only [mul_comm c] using hle)
  change Z^2/(Real.pi*(y/6)) * (peakPrimitive b-2*b*L) ≤ _
  calc
    _ = 2*(Z^2*(peakPrimitive b-2*b*L)/c) := by dsimp [c,angularScale]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hle' (by norm_num)

open Certificate76
open scoped BigOperators
noncomputable def finiteGain (j : ℕ) : ℝ := j*(finiteCode j:ℝ)/10^9
theorem finite_gain_round_down {j : ℕ} (hj : 0<j) :
    finiteGain j ≤ max 0 (peakPrimitive (finiteCap j)/(31416/10000) - 2*finiteCap j*(186/10000)/(314159/100000) -
      linearWeight regularTheta ((j-1:ℕ)/256)) := by
  have hn : (0:ℚ)<j := by exact_mod_cast hj
  have h := Nat.floor_le (show 0 ≤ (10^9:ℚ)*max 0 (primitiveRat (finiteCap j)/(31416/10000) - 2*finiteCap j*(186/10000)/(314159/100000) -
      baselineRat ((j-1:ℕ)/256)) / j from div_nonneg (mul_nonneg (by norm_num) (le_max_left _ _)) hn.le)
  change (finiteCode j:ℚ) ≤ _ at h
  have hq : (j:ℚ)*finiteCode j/10^9 ≤ max 0 (primitiveRat (finiteCap j)/(31416/10000) - 2*finiteCap j*(186/10000)/(314159/100000) -
      baselineRat ((j-1:ℕ)/256)) := by
    rw [le_div_iff₀ hn] at h
    linarith only [h]
  have hr := Rat.cast_le (K:=ℝ) |>.mpr hq
  push_cast at hr
  simpa only [finiteGain,primitiveRat_exact,baselineRat_exact,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat] using hr

noncomputable def finiteExtraMass (Q : ℝ) : ℝ :=
  ∑ i ∈ Finset.range 255, finiteGain (i+2)*
    ((fiveRoughJ (binUpper i*Q):ℝ)-(fiveRoughJ (binLower i*Q):ℝ))
noncomputable def finiteWeight (Q : ℝ) (q : ℕ) : ℝ :=
  linearWeight regularTheta (q/Q)+∑ i ∈ Finset.range 255, finiteGain (i+2)*binWeight Q i q

theorem finite_weight_sum {Q : ℝ} (hQ : 0≤Q) :
    (∑ j : fiveRoughModuli Q, (fiveRoughSieve j.val:ℝ)*finiteWeight Q j.val) =
      weightedFiveRoughJ regularTheta Q + finiteExtraMass Q := by
  classical
  rw [Finset.sum_coe_sort (fiveRoughModuli Q) (fun q => (fiveRoughSieve q:ℝ)*finiteWeight Q q)]
  calc
    _ = ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, (fiveRoughSieve q:ℝ)*finiteWeight Q q :=
      Finset.sum_subset (fun q h => (Finset.mem_filter.mp h).1) (fun q h hn => by simp only [fiveRoughSieve_zero_off_moduli h hn,Rat.cast_zero,zero_mul])
    _ = _ := by
      simp only [finiteWeight,mul_add,Finset.mul_sum,Finset.sum_add_distrib,weightedFiveRoughJ,finiteExtraMass]
      congr 1
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      rw [← bin_weight_sum hQ (Finset.mem_range.mp hi),Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      ring

open MeasureTheory Set
open scoped BigOperators

end TwinBrunSieve.Certificate92
