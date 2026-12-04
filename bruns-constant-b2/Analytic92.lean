import Discrepancy92

namespace TwinBrunSieve.Certificate92
set_option maxHeartbeats 500000
set_option maxRecDepth 16384
open Certificate76 Certificate90Fourier MeasureTheory Set Filter Topology
open scoped BigOperators
open private center_span_members center_subset_card from Pass90FullWindow
theorem finite_origin_energy {x y : ℝ} (hy : 0<y) (hQ3 : 3≤regularQ y) (hs : (twinPrimeInterval x y).Nonempty)
    (hLoss : finiteLoss x y (regularQ y) ≤ 186/10000)
    {q : ℕ} (hq : q∈fiveRoughModuli (regularQ y)) :
    ((centers x y (regularQ y)).card:ℝ)^2/(y/6)*finiteWeight (regularQ y) q ≤
      originEnergy (centers x y (regularQ y)) (fareyRadiusStar (regularQ y) q) := by
  classical
  let Q := regularQ y
  let Y := y/6
  let v := (q:ℝ)/Q
  let S := centers x y Q
  let Z := ((twinPrimeInterval x y).card:ℝ)
  let T := (S.card:ℝ)
  let r := fareyRadiusStar Q q
  have hQ : 0<Q := regularQ_positive hy
  have hY : 0<Y := div_pos hy (by norm_num)
  have hq1 : (1:ℝ)≤q := by exact_mod_cast (mem_fiveRoughModuli.mp hq).1
  have hq0 := zero_lt_one.trans_le hq1
  have hcut := fiveRoughModuli_le_cutoff hQ.le hq
  have hv : v∈Icc (0:ℝ) 1 := ⟨div_nonneg hq0.le hQ.le,(div_le_one hQ).mpr hcut⟩
  have hYeq : 16/49*Q^2=Y := regularQ_sq hy.le
  have hr : 0<r := fareyRadiusStar_pos hq0 hcut
  have hr' : r≤1/2 := by linarith only [fareyRadiusStar_double_le_one hq1 hcut]
  have hb : T^2/Y*linearWeight regularTheta v ≤ originEnergy S r := by
    have hm := vaaler_origin_energy hY.le hr hr' S (center_span_members hQ3)
    have h := regular_weight_exact hQ hq0 hcut
    rw [hYeq] at h
    change T^2/Y*linearWeight regularTheta ((q:ℝ)/Q) ≤ _
    rw [← h]
    convert hm using 1
    dsimp only [r,T]
    field_simp [hY.ne'] <;> ring
  have hT : 0≤T := Nat.cast_nonneg _
  have hscale := div_nonneg (sq_nonneg T) hY.le
  change T^2/Y * (linearWeight regularTheta v + ∑ i ∈ Finset.range 255, finiteGain (i+2)*binWeight Q i q) ≤ _
  by_cases existsBin : ∃ i∈Finset.range 255, binLower i<v ∧ v≤binUpper i
  · obtain ⟨i,hi,hl,hu⟩ := existsBin
    have hsingle : (∑ k ∈ Finset.range 255, finiteGain (k+2)*binWeight Q k q) = finiteGain (i+2) := by
      rw [Finset.sum_eq_single i,binWeight_as_indicator hQ,if_pos ⟨hl,hu⟩,mul_one]
      · intro j hj hne
        rw [binWeight_as_indicator hQ,if_neg (fun h => hne (bin_disjoint h ⟨hl,hu⟩)),mul_zero]
      · exact fun h => False.elim (h hi)
    rw [hsingle]
    have hi' := Finset.mem_range.mp hi
    have jL : 2 ≤ i+2 := by omega
    have jU : i+2≤256 := by omega
    let A : ℝ := finiteCap (i+2)
    obtain ⟨hAng,_⟩ := angularCap_bounds (i+2)
    have haeq : A=min 5 (angularCap (i+2):ℝ) := by simp [A,finiteCap]
    have hA : 0≤A := by rw [haeq]; exact le_min (by norm_num) hAng
    have hA4 : A≤5 := by rw [haeq]; exact min_le_left _ _
    have hAng' : A≤angularCap (i+2) := by rw [haeq]; exact min_le_right _ _
    have hu' : v≤((i+2:ℕ):ℝ)/256 := by simpa only [binUpper,Nat.cast_add,Nat.cast_ofNat] using hu
    have fit := angularCap_fit hQ hq0 (v:=v) rfl jL jU hu'
    rw [hYeq] at fit
    have hfit : A/angularScale y≤r := by
      apply (div_le_iff₀ (show 0<angularScale y by unfold angularScale; positivity)).2
      exact hAng'.trans (by simpa only [angularScale,mul_comm r,mul_assoc] using fit)
    have hpeak := finite_window_lower hy hQ3 hs hA hA4 hfit hr'
    have hz : T≤Z := by
      dsimp [T,S,Z,Q]; rw [center_subset_card hy hQ3]
      exact_mod_cast Finset.card_le_card (show largeTwinPrimeInterval x y (regularQ y)⊆twinPrimeInterval x y
        from fun p hp => (mem_largeTwinPrimeInterval.mp hp).1)
    have hg := finite_gain_round_down (j:=i+2) (by omega)
    have hl' : (((i+2-1:ℕ):ℝ)/256)=binLower i := by simp [binLower]
    rw [hl'] at hg
    have hweight := regular_weight_antitone (a:=binLower i) (by unfold binLower; positivity) hl.le
    have hwb := (linearWeight_bounds (by norm_num : 0<regularTheta) (by norm_num) hv).1.le
    by_cases hzero : peakPrimitive A/(31416/10000)-2*A*(186/10000)/(314159/100000)-linearWeight regularTheta (binLower i)≤0
    · rw [max_eq_left hzero] at hg
      apply le_trans _ hb
      apply mul_le_mul_of_nonneg_left _ hscale
      linarith only [hg]
    · rw [max_eq_right (le_of_not_ge hzero)] at hg
      have hpos : 0≤peakPrimitive A := by
        by_contra! hneg
        have hh := div_nonpos_of_nonpos_of_nonneg hneg.le (by norm_num : (0:ℝ)≤31416/10000)
        linarith only [hh,lt_of_not_ge hzero,hwb,hweight,div_nonneg (show 0≤2*A*(186/10000) by positivity) (by norm_num : (0:ℝ)≤314159/100000)]
      have hpi := div_le_div_of_nonneg_left hpos Real.pi_pos (by linarith only [Real.pi_lt_d4] : Real.pi≤31416/10000)
      have hcost : 2*A*finiteLoss x y (regularQ y)/Real.pi ≤ 2*A*(186/10000)/(314159/100000) := by
        apply div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hLoss (by positivity)) (by norm_num)
        linarith only [Real.pi_gt_d20]
      have hmodel : linearWeight regularTheta v+finiteGain (i+2) ≤
          (peakPrimitive A-2*A*finiteLoss x y (regularQ y))/Real.pi := by
        rw [sub_div]
        linarith only [hg,hweight,hpi,hcost]
      by_cases hneg : linearWeight regularTheta v+finiteGain (i+2)≤0
      · exact (mul_nonpos_of_nonneg_of_nonpos hscale hneg).trans (integral_nonneg fun _ => sq_nonneg _)
      · apply le_trans (mul_le_mul_of_nonneg_left hmodel hscale)
        apply le_trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (pow_le_pow_left₀ hT hz 2) hY.le)
          ((le_of_not_ge hneg).trans hmodel))
        convert hpeak using 1 <;> dsimp [Z,Y,A] <;> ring
  · have hzero : (∑ i ∈ Finset.range 255, finiteGain (i+2)*binWeight Q i q) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [binWeight_as_indicator hQ,if_neg (fun h => existsBin ⟨i,hi,h⟩),mul_zero]
    simpa only [hzero,add_zero] using hb

theorem finite_extra_lower (hcodes : (∑ i ∈ Finset.range 255, finiteCode (i+2))=581498011) {Q : ℝ} (hQ : 10^19≤Q) (hl : 2≤Real.log Q) :
    (58149/100000)*actualSieveA2*(2*Real.log Q-4) ≤ finiteExtraMass Q := by
  let B := actualSieveA2*(2*Real.log Q-4)
  have hB : 0≤B := mul_nonneg laurent_leading_coefficient_pos.le (by linarith)
  have hc := congrArg (fun n : ℕ => (n:ℝ)) hcodes
  push_cast at hc
  have hsum : 58149/100000 ≤ ∑ i ∈ Finset.range 255, (finiteCode (i+2):ℝ)/10^9 := by
    rw [← Finset.sum_div,hc]; norm_num
  calc
    _ = (58149/100000)*B := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hsum hB
    _ = ∑ i ∈ Finset.range 255, (finiteCode (i+2):ℝ)/10^9*B := Finset.sum_mul ..
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i hi
      have h := mul_le_mul_of_nonneg_left (finite_band_mass hQ hl (Finset.mem_range.mp hi))
        (show 0≤finiteGain (i+2) by unfold finiteGain; positivity)
      apply le_trans _ h
      apply le_of_eq
      change _ = finiteGain (i+2)*(B/((i:ℝ)+2))
      unfold finiteGain; push_cast; field_simp; ring

theorem finite_denominator (hcodes : (∑ i ∈ Finset.range 255, finiteCode (i+2))=581498011) {y : ℝ} (hy : 0<y) (hl : 440≤Real.log y) :
    Real.log y*(Real.log y+11351/1000) ≤ (4/actualSieveA2)*
      (weightedFiveRoughJ regularTheta (regularQ y)+finiteExtraMass (regularQ y)) := by
  let l := Real.log y
  let t := Real.log (regularQ y)
  have hl' : 440≤l := hl
  have ht : l/2-337/1000≤t := by
    dsimp only [l,t]; rw [regularQ_log hy]; linarith only [finite_kernel_inputs.1]
  have hQ := finite_cutoff_large hy (by linarith : 270≤Real.log y)
  have hb := finite_base_lower (by linarith only [hQ] : 1000≤regularQ y)
  have he := finite_extra_lower hcodes hQ (show 2≤t by linarith)
  have ha : 0<actualSieveA2 := laurent_leading_coefficient_pos
  have hnum : l*(l+11351/1000) ≤ 4*((t^2+5298/1000*t-20)+58149/100000*(2*t-4)) := by
    have hsq := pow_le_pow_left₀ (by linarith only [hl'] : 0≤l/2-337/1000) ht 2
    nlinarith only [hsq,ht,hl']
  have h' := mul_le_mul_of_nonneg_left hnum ha.le
  rw [div_mul_eq_mul_div,le_div_iff₀ ha]
  change actualSieveA2*(t^2+5298/1000*t-20) ≤ _ at hb
  change 58149/100000*actualSieveA2*(2*t-4) ≤ _ at he
  change l*(l+11351/1000)*actualSieveA2 ≤ _
  linarith only [h',hb,he]

open Filter Topology Certificate76
open scoped BigOperators
open private center_mod_sifted from Pass90FullWindow

theorem finite_denominator_times_count {x y : ℝ} (hy : 0<y) (hQ : 3≤regularQ y)
    (hn : (twinPrimeInterval x y).Nonempty) (hLoss : finiteLoss x y (regularQ y)≤186/10000) :
    let T := ((centers x y (regularQ y)).card:ℝ)
    T^2/(y/6)*(weightedFiveRoughJ regularTheta (regularQ y)+finiteExtraMass (regularQ y)) ≤ T := by
  intro T
  let Q := regularQ y
  let S := centers x y Q
  let W := finiteWeight Q
  have hg := weighted_farey_energy (by linarith : 1≤regularQ y) S (center_mod_sifted hQ)
  rw [← finite_weight_sum (regularQ_positive hy).le,Finset.mul_sum]
  apply le_trans _ hg
  apply Finset.sum_le_sum
  intro j _
  have h := finite_origin_energy hy hQ hn hLoss j.property
  have hh := mul_le_mul_of_nonneg_left h (fiveRoughSieve_positive_on_moduli j.property).le
  change T^2/(y/6)*((fiveRoughSieve j.val:ℝ)*W j.val) ≤ _
  rw [mul_left_comm]
  exact hh

theorem finite_sifted_bound {x y : ℝ} (hy : 0<y) (hQ : 3≤regularQ y) (hn : (twinPrimeInterval x y).Nonempty) (hLoss : finiteLoss x y (regularQ y)≤186/10000)
    {D : ℝ} (hD : 0<D) (hcert : D≤(4/actualSieveA2)*(weightedFiveRoughJ regularTheta (regularQ y)+finiteExtraMass (regularQ y))) :
    ((centers x y (regularQ y)).card:ℝ) ≤ 8*twinConstant*y/D := by
  let T := ((centers x y (regularQ y)).card:ℝ)
  have hC := twinConstant_pos
  let Y := y/6
  let J := weightedFiveRoughJ regularTheta (regularQ y)+finiteExtraMass (regularQ y)
  have hY : 0<Y := div_pos hy (by norm_num)
  have ha : 0<actualSieveA2 := laurent_leading_coefficient_pos
  have hscale : 4/actualSieveA2=48*twinConstant := by
    rw [actualSieveA2,laurent_leading_coefficient]; simp [div_eq_mul_inv] <;> ring
  have hmain : D ≤ (48*twinConstant)*J := by
    rwa [← hscale]
  have hcount := finite_denominator_times_count hy hQ hn hLoss
  change T^2/Y*J ≤ T at hcount
  by_cases hz : T=0
  · change T≤_; rw [hz]; positivity
  · have hT := lt_of_le_of_ne (show 0≤T from Nat.cast_nonneg _) (Ne.symm hz)
    have hprod : T*J≤Y := by
      apply (le_of_mul_le_mul_left (a:=T) _ hT)
      have hh := mul_le_mul_of_nonneg_right hcount hY.le
      rw [div_mul_eq_mul_div,div_mul_cancel₀ _ hY.ne'] at hh
      nlinarith only [hh]
    apply (le_div_iff₀ hD).mpr
    have h1 := mul_le_mul_of_nonneg_left hmain hT.le
    have h2 := mul_le_mul_of_nonneg_left hprod (show 0≤48*twinConstant by positivity)
    dsimp [Y] at h2
    change T*D ≤ _
    calc
      _ ≤ T*(48*twinConstant*J) := h1
      _ = 48*twinConstant*(T*J) := by ring
      _ ≤ _ := h2
      _ = _ := by ring

open Certificate76
open private center_subset_card from Pass90FullWindow

end TwinBrunSieve.Certificate92

namespace TwinBrunSieve.Certificate92Cost
theorem origin_cost {y C k : ℝ} (hy : 0<y) (hl : 440≤Real.log y)
    (hC : (132032359:ℝ)/10^8≤C) (hcut : k≤3*Real.sqrt y) :
    8*C*y/(Real.log y*(Real.log y+11351/1000)) + k < 8*C*y/(Real.log y*(Real.log y+227/20)) := by
  let l := Real.log y
  let R := Real.sqrt y
  have hl' : 440≤l := hl
  have hlog : 0<l := by linarith only [hl']
  have hR : 0<R := Real.sqrt_pos.mpr hy
  have hRs : R^2=y := Real.sq_sqrt hy.le
  have he := Real.pow_div_factorial_le_exp (l/2) (show 0≤l/2 by positivity) 8
  have hexp : Real.exp (l/2)=R := by rw [← Real.log_sqrt hy.le, Real.exp_log hR]
  rw [hexp] at he
  norm_num [Nat.factorial] at he
  have hpow := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤440) hl' 5) (show 0≤l^3 by positivity)
  have hr : 2000*l^3≤R := by nlinarith only [he,hpow,pow_pos hlog 3]
  have hp := mul_le_mul (show l+11351/1000≤2*l by linarith only [hl'])
    (show l+227/20≤2*l by linarith only [hl']) (show 0≤l+227/20 by positivity) (by positivity : 0≤2*l)
  have hprod : l*(l+11351/1000)*(l+227/20)≤4*l^3 := by
    nlinarith only [mul_le_mul_of_nonneg_left hp hlog.le]
  have hK : 3*R*(l*(l+11351/1000)*(l+227/20)) < 8*C*y*(1/1000) := by
    nlinarith only [mul_le_mul_of_nonneg_right hprod (show 0≤3*R by positivity),
      mul_le_mul_of_nonneg_right hr hR.le, hRs, mul_le_mul_of_nonneg_right hC hy.le,hy]
  apply (add_le_add_left hcut _).trans_lt
  change 8*C*y/(l*(l+11351/1000))+3*R < 8*C*y/(l*(l+227/20))
  have hd1 : 0<l*(l+11351/1000) := by positivity
  have hd2 : 0<l*(l+227/20) := by positivity
  rw [lt_div_iff₀ hd2,add_mul,div_mul_eq_mul_div,← lt_sub_iff_add_lt,div_lt_iff₀ hd1]
  nlinarith only [mul_lt_mul_of_pos_right hK hlog]

end TwinBrunSieve.Certificate92Cost

namespace TwinBrunSieve.Certificate92
/-- Extra logarithmic Brun-tail density saved by the bootstrap shift. -/
theorem bootstrap_density_gap {u C : ℝ} (hu : 440≤u)
    (hC : (132032359:ℝ)/10^8≤C) :
    16*C/(u*(u+227/20)) + 15/u^3 ≤ 16*C/(u*(u+53/5)) := by
  have hp : 0<u := by linarith
  have h1 : 0<u+53/5 := by positivity
  have h2 : 0<u+227/20 := by positivity
  have hd := mul_le_mul
    (show u+53/5≤(513/500)*u by linarith)
    (show u+227/20≤(513/500)*u by linarith)
    h2.le (show 0≤(513/500)*u by positivity)
  have hx : 15*(513/500:ℝ)^2 ≤ 12*C := by linarith only [hC]
  have hz : 15*((u+53/5)*(u+227/20)) ≤ 12*C*u^2 := by
    nlinarith only [hd,mul_le_mul_of_nonneg_right hx (sq_nonneg u)]
  have eq : 16*C/(u*(u+53/5))-16*C/(u*(u+227/20)) =
      12*C/(u*(u+53/5)*(u+227/20)) := by
    field_simp [hp.ne',h1.ne',h2.ne'] <;> ring
  rw [add_comm,← le_sub_iff_add_le,eq]
  apply (div_le_div_iff₀ (pow_pos hp _) (by positivity)).mpr
  nlinarith only [mul_le_mul_of_nonneg_right hz hp.le]
end TwinBrunSieve.Certificate92
